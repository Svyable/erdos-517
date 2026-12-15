"""Exhaustive small instances: interval cuts vs an independent matcher."""
from itertools import combinations_with_replacement

def match(ns, used=frozenset()):
    return not ns or any(match(ns[1:], used | {x}) for x in ns[0] - used)

def cuts(S, windows):
    ns = [frozenset(x for x in S if a <= x <= b) for a,b in windows]
    if not all(ns): return False
    return all(sum(n <= {x for x in S if a <= x <= b} for n in ns)
               <= sum(a <= x <= b for x in S)
               for a in S for b in S if a <= b)

def check():
    total = 0
    for k in range(1,7):
        P = list(range(k))
        wins = list(combinations_with_replacement(P,2))
        for mask in range(1<<k):
            S = [x for x in P if mask>>x&1]
            for r in range(4):
                for W in combinations_with_replacement(wins,r):
                    ns = [frozenset(x for x in S if a <= x <= b) for a,b in W]
                    if cuts(S,W) != match(ns):
                        raise AssertionError((S,W))
                    total += 1
    S = [2,5]
    W = [(1,5),(2,5),(2,7)]
    if cuts(S,W) or not all(cuts(S,W[:i]+W[i+1:]) for i in range(3)):
        raise AssertionError("triple-only obstruction")
    print(f"PASS: {total} complete instances; sharp three-request witness.")

if __name__ == "__main__":
    check()
