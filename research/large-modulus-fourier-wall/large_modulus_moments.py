"""Exact integer and Gaussian-integer tests for the large-modulus Fourier collision wall.
No floating point, probability assumptions, or third-party dependencies.
"""
from collections import defaultdict
from itertools import combinations
from random import Random


def residue_energy(weights, q):
    bins = defaultdict(int)
    for n, a in weights.items():
        bins[n % q] += a
    return sum(a * a for a in bins.values())


def frequency_baseline(weights):
    return sum(a * a for a in weights.values())


def direct_pair_energy(weights, q):
    terms = list(weights.items())
    return sum(a * a for _, a in terms) + 2 * sum(
        a * b for (n, a), (m, b) in combinations(terms, 2)
        if (n - m) % q == 0
    )


def wide_pair_energy(weights, q):
    return frequency_baseline(weights) + 2 * sum(
        weights[n] * weights[n + q]
        for n in weights if n + q in weights
    )


def check(weights, N):
    assert weights and min(weights) >= 0 and max(weights) <= N
    k = len(weights)
    exceptional = []
    extra = 0
    for q in range(N // 2 + 1, N + 1):
        c = sum(1 for n, m in combinations(weights, 2) if abs(n - m) == q)
        assert c == sum(1 for n in weights if n + q in weights)
        if c:
            exceptional.append(q)
        extra += c
        assert residue_energy(weights, q) == direct_pair_energy(weights, q)
        assert residue_energy(weights, q) == wide_pair_energy(weights, q)
        ones = {n: 1 for n in weights}
        variance_times_q = q * residue_energy(ones, q) - k * k
        assert variance_times_q == q * (k + 2 * c) - k * k
    assert extra == sum(
        1 for n, m in combinations(weights, 2) if abs(n - m) > N / 2
    )
    assert len(exceptional) <= min(N - N // 2, k * (k - 1) // 2)
    return len(exceptional), extra


if __name__ == "__main__":
    cases = 0
    # Boundary/null: single or full support, q=N and both parities.
    for N, weights in [
        (1, {0: 1, 1: -2}), (2, {0: 1, 2: -2}),
        (16, {0: 1, 16: -3}), (16, {0: 1, 8: 2, 16: 1}),
        (20, {n: 1 for n in range(21)}),
        (20, {1: 2, 5: 0, 18: -7}),
    ]:
        check(weights, N)
        cases += 1
    rng = Random(517)
    # Signed perturbation pairs, independent of the positions of support.
    for N in (8, 16, 37, 64, 101, 400):
        for k in range(1, min(N + 1, 12)):
            for _ in range(9):
                indices = rng.sample(range(N + 1), k)
                w = {n: rng.choice([-7, -3, -1, 1, 2, 5]) for n in indices}
                check(w, N)
                perturbed = dict(w)
                perturbed[indices[0]] += 11
                check(perturbed, N)
                cases += 2

    # Sparse high-cutoff analogue; enumerate actual differences, not 2^19 moduli.
    N = 2 ** 19
    w = {n: (-1) ** n for n in range(130)}
    w.update({2 ** 18: 5, 2 ** 19: -7})
    pairs = list(combinations(sorted(w), 2))
    wide = {m - n for n, m in pairs if m - n > N // 2}
    assert len(wide) < 300 and len(w) * len(w) < N / 8
    for q in sorted(wide) + [N // 2 + 1, N // 2 + 7, N - 1, N]:
        assert residue_energy(w, q) == wide_pair_energy(w, q)
    exceptional = len(wide)
    wide_count = sum(1 for n, m in pairs if m - n > N // 2)
    cases += 1

    # Exact Hermitian Gram identity with Gaussian-integer complex weights.
    for N in (2, 5, 16, 31, 63):
        for _ in range(25):
            indices = rng.sample(range(N + 1), rng.randint(1, min(10, N + 1)))
            wc = {i: (rng.randint(-5, 5), rng.randint(-5, 5)) for i in indices}
            for q in range(N // 2 + 1, N + 1):
                bins = defaultdict(lambda: (0, 0))
                for n, value in wc.items():
                    old = bins[n % q]
                    bins[n % q] = (old[0] + value[0], old[1] + value[1])
                lhs = sum(a * a + b * b for a, b in bins.values())
                rhs = sum(a * a + b * b for a, b in wc.values())
                rhs += 2 * sum(
                    wc[n][0] * wc[n + q][0] + wc[n][1] * wc[n + q][1]
                    for n in wc if n + q in wc
                )
                assert lhs == rhs
            cases += 1

    print(
        f"PASS: {cases} exact support/weighted Parseval-proxy tests; "
        f"lacunary exceptional moduli={exceptional}, wide pairs={wide_count}"
    )
