# Verifying the theorem

Use the two commands at the top level in the [README](../README.md#check-the-result). The Lake package supplies the pinned dependencies. The verification command is `lake env python -X utf8 scripts/verify.py`. It compiles the entire import graph in an empty temporary directory and removes it on exit. To reduce memory use, set the environment variable `FAN_JOBS` to 1. The default is 3.

## What to read first

| File | Role |
| --- | --- |
| [StandardFan](../lean/StandardFan.lean) | Independent definition of the fan, the graph containment condition and the least forcing order. Only mathlib is imported. |
| [SemanticBridge](../lean/SemanticBridge.lean) | Equivalence between the graph copy and the matching in the neighbourhood of a centre. |
| [FanReview](../lean/FanReview.lean) | Links exactness in the internal statement to the independent least-order formulation. Proves `WindmillAudit.threshold_is_least`. |
| [RoundFive](../lean/RoundFive.lean) | The internal sharp threshold and both bounds for the 25-vertex case. |
| [UniversalAudit](../lean/UniversalAudit.lean) | `WindmillAudit.main` and `four_six_all` for arbitrary finite vertex types. |
| [OddException](../lean/OddException.lean) | An independent check that extending the stated equivalence to the pair $(3,3)$ fails. |

Some intermediate names refer to cases left open by an earlier reduction. The entry point imports the lemmas that close them. Follow [the final statement](../lean/UniversalAudit.lean) to see the quantified ranges.

## What the verifier checks

1. `python scripts/verify.py --integrity` compares the 181 Lean sources with the [SHA-256 inventory](../verification/lean.SHA256) and checks their import structure. The short command alone does not check the proofs.
2. The full run checks Lean 4.37.0, the mathlib revision in [lakefile.toml](../lakefile.toml) and the absence of tracked changes in that checkout. The exact transitive dependency revisions are in [lake-manifest.json](../lake-manifest.json). To list just the mathlib modules to cache, run `python scripts/verify.py --imports`.
3. Each source is compiled with its project dependencies built from this run. The script checks the axiom reports for the main declarations. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
4. Lean's `leanchecker --fresh --verbose UniversalAudit` replays the declarations. See [the recorded run](../verification/replay.txt) for the printed definitions, axiom reports and outcome.

The paper and the formalization use the same graph statement. The project files record the full formal argument. Human-readable proofs may combine several cases treated individually in Lean.
