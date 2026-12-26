"""Recheck the entire proof from an empty build directory under lake env."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'lean'
JOBS = int(os.getenv('FAN_JOBS', '3'))
REV = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
ENTRY = 'SplitAudit'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def capture(cmd, cwd=ROOT):
    return subprocess.check_output(cmd, cwd=cwd, encoding='utf-8').strip()


def sources():
    expected = {name: h for h, name in
                (r.split('  ') for r in (ROOT/'verification/lean.SHA256').read_text().splitlines())}
    files = {f.stem: f.read_bytes() for f in SOURCE.glob('*.lean')}
    actual = {'lean/' + m + '.lean': sha256(data).hexdigest() for m, data in files.items()}
    check(actual == expected, 'Source inventory or SHA-256 mismatch')
    deps, mathlib = {}, set()
    for name, data in files.items():
        code = data.decode('utf-8-sig')
        check(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|ofReduceBool|run_cmd|initialize|extern|opaque|elab_rules)\b', code), name)
        imported = set(re.findall(r'^\s*import\s+(\S+)', code, re.M))
        extra = {i for i in imported if i.startswith('Mathlib.')}
        mathlib.update(extra)
        deps[name] = imported - extra
    seen, stack = set(), [ENTRY]
    while stack:
        m = stack.pop()
        seen.add(m)
        stack.extend(deps[m] - seen)
    check(seen == set(files), 'Orphaned project source')
    check(not deps['StandardFan'], 'Specification independence')
    return files, deps, sorted(mathlib)


def run():
    files, deps, libraries = sources()
    if sys.argv[1:] == ['--imports']:
        print(' '.join(libraries))
        return
    if sys.argv[1:] == ['--integrity']:
        print('PASS. Verified source hashes and import graph for', len(files), 'modules.')
        return
    check(len(sys.argv) == 1, 'Options: --integrity, --imports, or none for full verification')
    prefix = Path(capture(['lean', '--print-prefix']))
    exe = '.exe' if os.name == 'nt' else ''
    lean = str(prefix / 'bin' / ('lean' + exe))
    checker = str(prefix / 'bin' / ('leanchecker' + exe))
    version = capture([lean, '--version'])
    print(version, flush=True)
    check('version 4.37.0,' in version, 'Unexpected Lean toolchain')
    paths = [Path(p).resolve() for p in os.environ.get('LEAN_PATH', '').split(os.pathsep)
             if p and Path(p).resolve() not in (ROOT, SOURCE, ROOT/'.lake/build/lib/lean')]
    libs = [p.parents[3] for p in paths if (p/'Mathlib/Combinatorics/SimpleGraph/Copy.olean').is_file()]
    check(len(libs) == 1, 'Run under lake env after fetching the mathlib cache')
    check(capture(['git', 'rev-parse', 'HEAD'], libs[0]) == REV, 'Unexpected mathlib revision')
    check(not capture(['git', 'status', '--porcelain', '--untracked-files=no'], libs[0]), 'Modified mathlib')
    print('mathlib', REV, flush=True)
    with tempfile.TemporaryDirectory(prefix='fan-ramsey-') as tmp:
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join([tmp] + [str(p) for p in paths])
        env['LEAN_NUM_THREADS'] = '2'
        for m, data in files.items():
            (Path(tmp)/(m+'.lean')).write_bytes(data)

        def build(m):
            process = subprocess.run([lean, '-j', '2', '-o', m+'.olean', m+'.lean'],
                                     cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     encoding='utf-8')
            if process.returncode or any(x in process.stdout for x in ('sorryAx', 'ofReduceBool')):
                raise RuntimeError(m + '\n' + process.stdout)
            return process.stdout

        done, active, pending = {}, {}, set(files)
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            while pending or active:
                for m in sorted(pending):
                    if deps[m] <= done.keys():
                        active[pool.submit(build, m)] = m
                        pending.remove(m)
                check(active, 'Cyclic imports')
                for fut in wait(active, return_when=FIRST_COMPLETED).done:
                    m = active.pop(fut)
                    done[m] = fut.result()
                    if len(done) % 20 == 0:
                        print('Rebuilt', len(done), 'of', len(files), flush=True)
        reports = re.findall(r"'([^\r\n]+?)' depends on axioms: (.+)", '\n'.join(done.values()))
        check(all(a == '[propext, Classical.choice, Quot.sound]' for _, a in reports), 'Axiom check failed')
        required = sorted(set(re.findall(r'^#print axioms (\S+)', files[ENTRY].decode('utf-8-sig'), re.M)))
        check({'FanShort.main','FanShort.least_threshold','FanShort.four_six_all','FanShort.two_step_fan','FanShort.Boundary.counts_insufficient'} <= set(required), 'Audit scope')
        for name in required:
            check(name in dict(reports), 'Missing axiom report for ' + name)
        print(done[ENTRY].rstrip(), flush=True)
        print(len(files), 'modules compiled. Replaying in a fresh Lean kernel environment.', flush=True)
        # --fresh replays all constants of the transitive import closure.
        # The check in sources() guarantees that ENTRY reaches every project module.
        subprocess.run([checker, '--fresh', '--verbose', ENTRY], cwd=tmp, env=env, check=True)
        print('PASS. Verified the short threshold proof, least tail, R(F4,F6)=25, finite partition theorem and both boundary families.')


if __name__ == '__main__':
    run()
