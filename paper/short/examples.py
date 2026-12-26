"""Reconstruct the two 35-vertex examples on page 3 of the companion note.

Run with Python 3.8 or later. Only the Python standard library is used.
The parameter families and the general recognition theorem are proved in Lean.
"""
from functools import lru_cache


def build(same):
    """Start with a complete bipartite graph and apply the specified edits."""
    A, B = set(range(17)), set(range(17, 35))
    G = {u: B.copy() if u in A else A.copy() for u in range(35)}

    def star(v, leaves):
        for u in leaves:
            G[v].add(u)
            G[u].add(v)

    def remove(v, endpoints):
        for u in endpoints:
            G[v].remove(u)
            G[u].remove(v)

    if same:
        x, y, z = 0, 5, 10
        star(x, range(1, 5))
        star(y, range(6, 10))
        # I = 17..24, P = 25..29, Q = 30..34.
        star(25, [31, 32, 33])
        star(30, [26, 27, 28])
        star(29, [34])
        remove(x, range(30, 35))
        remove(y, range(25, 30))
    else:
        x, y, z = 0, 17, 5
        star(x, range(1, 5))
        star(y, range(18, 22))
        star(22, [23, 24, 25])
        remove(x, [y, 22, 23, 24, 25])
        remove(y, [5, 6, 7])
    return G, A, B, x, y, z


def largest_fan(G):
    """Match a chosen vertex to each possible partner or leave it unmatched."""
    @lru_cache(None)
    def matching(S):
        if not S:
            return 0
        u = max(S, key=lambda v: len(G[v] & S))
        partners = G[u] & S
        if not partners:
            return 0
        T = S - {u}
        return max(matching(T), 1 + max(matching(T - {v}) for v in partners))

    return max(matching(frozenset(neighbours)) for neighbours in G.values())


def recognize(G, m):
    """Return the two-step set at each vertex, using just the graph and m."""
    near = {x: {y for y in G if len(G[x] & G[y]) >= 2*m-1} for x in G}
    return {x: set().union(*(near[z] for z in near[x])) for x in G}


def check(condition):
    if not condition:
        raise ValueError("The example failed a check")


def run():
    for same in (True, False):
        G, A, B, x, y, z = build(same)
        check(all(u not in G[u] and all(u in G[v] for v in G[u]) for u in G))
        check(len(G) == 35 and min(map(len, G.values())) == 17)
        check(y not in G[x] and len(G[x]) == len(G[y]) == 17)
        check(largest_fan(G) == 4)
        sides = recognize(G, 5)
        check(all(sides[u] == (A if u in A else B) for u in G))
        check(max(len(sides[u] & G[u]) for u in G) == 4)
        counts = tuple(len(G[u] & G[v]) for u, v in [(x, y), (x, z), (y, z)])
        check(counts == (8, 13, 13 if same else 4))
        check((y in sides[x]) == same)
        print("Same side" if same else "Opposite sides",
              "   c(x,y), c(x,z), c(y,z) =", counts)
    print("PASS. Both graphs avoid F_5 and the test recovers both partitions.")


if __name__ == "__main__":
    run()
