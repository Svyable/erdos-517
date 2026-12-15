"""Exact Gaussian-integer regression for the sharp large-modulus energy wall.
No floating point, random independence, or third-party dependencies.
"""
from collections import defaultdict
from random import Random


def norm2(z):
    return z[0] * z[0] + z[1] * z[1]


def energy(weights, q):
    bins = defaultdict(lambda: (0, 0))
    for n, z in weights.items():
        x, y = bins[n % q]
        bins[n % q] = (x + z[0], y + z[1])
    return sum(norm2(z) for z in bins.values())


def check(weights, N):
    assert N >= 1 and weights
    assert 0 <= min(weights) and max(weights) <= N
    lo = {n: z for n, z in weights.items() if 2 * n < N}
    hi = {n: z for n, z in weights.items() if 2 * n > N}
    a, b, k = len(lo), len(hi), len(weights)
    E = sum(norm2(z) for z in weights.values())
    M = (N + 1) // 2
    D, exceptional = 0, set()
    for q in range(N // 2 + 1, N + 1):
        cross = [(n, m) for n in lo for m in hi if m - n == q]
        if cross:
            exceptional.add(q)
        dot = sum(
            lo[n][0] * hi[m][0] + lo[n][1] * hi[m][1]
            for n, m in cross
        )
        Eq = energy(weights, q)
        assert Eq - E == 2 * dot
        D += abs(Eq - E)
    # D <= sqrt(a*b) * E <= k*E/2, checked without square roots.
    assert D * D <= a * b * E * E
    assert 2 * D <= k * E
    assert len(exceptional) <= a * b
    assert M == len(range(N // 2 + 1, N + 1))
    return D, E, M, exceptional


def main():
    tests = 0
    # For a=b=s and N=2s^2, every tested q has exactly one collision.
    # The sharp weighted deviation inequality holds with equality.
    for s in range(1, 21):
        N = 2 * s * s
        weights = {i: (1, 0) for i in range(s)}
        weights.update({N - s * j: (1, 0) for j in range(s)})
        D, E, M, exceptional = check(weights, N)
        assert len(exceptional) == M == s * s
        assert D == 2 * s * s
        assert D * D == s * s * E * E
        assert 2 * D == len(weights) * E
        tests += 1

    # Empty half, middle point, q=N, odd/even threshold, dense null.
    for N in (1, 2, 3, 4, 5, 7, 8, 17, 40, 41):
        samples = (
            {0: (1, 0)}, {N: (1, 1)}, {N // 2: (1, 0)},
            {0: (2, 3), N: (-1, 1)},
            {n: (n + 1, (-1) ** n) for n in range(N + 1)}
        )
        for weights in samples:
            check(weights, N)
            tests += 1

    # Signed and complex phase perturbation pairs.
    rng = Random(51717)
    for N in (7, 18, 32, 65, 100, 127, 199):
        for _ in range(80):
            indices = rng.sample(range(N + 1), rng.randint(1, min(N + 1, 22)))
            weights = {i: (rng.randint(-9, 9), rng.randint(-9, 9)) for i in indices}
            check(weights, N)
            changed = dict(weights)
            ix = indices[0]
            changed[ix] = (weights[ix][0] + 1, weights[ix][1] - 1)
            check(changed, N)
            tests += 2
    print(f"PASS {tests} exact Gaussian-integer tests; sharp equality at 20 balanced designs")


if __name__ == "__main__":
    main()
