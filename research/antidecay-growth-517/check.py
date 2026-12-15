#!/usr/bin/env python3
"""Anti-decay growth: numeric controls. No main-statement claim.
Positive: c_n=exp(-n loglog(n+16)/2) meets #36 anti-decay bound
exp(-rho psi_j n)/j for n<=b_j (rho=1.05) and root-decays.
Falsifier: bounded psi (c_n=exp(-n)) fails root decay at R=2.
Boundary: rho=1 exactly; growth price at r=(log n)^2."""
import math

def req(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")

def psi(n):
    return math.log(math.log(n + 16))

def b(j):
    return math.ceil(j * math.log(j + 2))

# positive: anti-decay lower bound met (log scale, h0=1)
for j in [1000, 5000, 50000]:
    for rho in [1.05, 1.2]:
        for n in [b(j) - b(j - 1), b(j) // 2, b(j)]:
            lhs = -math.log(j) - rho * psi(j) * n   # log anti-decay bound
            rhs = -n * psi(n) / 2                    # log c_n, psi_tilde=psi/2
            req(rhs >= lhs, f"antidecay j={j} rho={rho} n={n}")
    print(f"j={j} b_j={b(j)} psi_j={psi(j):.4f} anti-decay met at rho=1.05")
# boundary: unscaled psi_n > rho*psi_j at n=b_j for rho=1.05, j=1000
# (psi_{b_j}/psi_j -> 1 only slowly); scaling psi_tilde=psi/2 is
# what makes the instantiation work at every rho>=1.
req(psi(b(1000)) > 1.05 * psi(1000), "unscaled boundary")
print("boundary: unscaled psi_{b_j}>1.05 psi_j at j=1000; psi_tilde=psi/2 fixes it")
# root decay: psi_n exceeds any fixed R eventually (sampled)
for R in [1.0, 2.0, 3.0]:
    n = 16
    while psi(n) <= R:
        n = int(n * 1.5) + 1
        req(n < 10**12, "root decay search")
    req(-n * psi(n) <= -R * n, f"root decay R={R}")
    print(f"root decay: psi_n>{R} by n={n}, c_n<=exp(-{R}n)")
# falsifier: bounded psi=1 fails R=2 for all n
for n in [10, 1000, 100000]:
    req(-n * 1.0 > -2.0 * n, "falsifier bounded psi")
print("falsifier: bounded psi=1 never root-decays at R=2 (correctly rejected)")
# growth price: log M >= n(log r - rho psi_j) - log j, r=(log n)^2, n=b_j
for j in [200, 1000, 5000]:
    n = b(j); r = (math.log(n)) ** 2; rho = 1.05
    price = n * (math.log(r) - rho * psi(j)) - math.log(j)
    req(price > 0, f"growth price positive j={j}")
    # loglog M scale vs sqrt(r)=log n: price/n/psi(n) -> 2-rho-ish
    print(f"j={j} n={n} log r={math.log(r):.3f} rho*psi_j={rho*psi(j):.3f} "
          f"log M >= {price:.1f} (price/(n psi_n)={price/(n*psi(n)):.3f})")
print("ANTIDECAY-GROWTH CHECK OK")
