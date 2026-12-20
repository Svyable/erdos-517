# A common witness for all missing rows, and the four coefficients that defeat it

**Erdős 517 remains open.** This is a counterexample to a proposed relaxation. Even imposing the exact simultaneous signed convolution equations at *every missing exponent*, the absolute inequalities at every exponent and the signed equations at infinitely many positive supported exponents does not suffice. The series below has infinitely many zeros. Its trial symbol is entire but is not its logarithmic derivative.

## The two products

Write D for the Euler operator and use the zero-free target equation DA=HA with H(0)=0. Equivalently B=(1+H)A should equal A+DA. Set

    b_i=i+4,   N_0=1,   N_{i+1}=b_i N_i,   x_i=(i+1)^(-10 N_i),   t_i=x_i z^(N_i).
    θ_i=π/b_i,   p_i=2 cos θ_i,   f_{ik}=sin((k+1)θ_i)/sin θ_i.
    R_0=0,   R_i=x_{i-1}^{b_{i-1}}/x_i=((i+1)/i)^(10 N_i)  for i≥1.
    c_i=(N_i+1)p_i−R_i.

Define entire functions by

    A = ∏ A_i,       A_i = Σ_{k=0}^{b_i−2} f_{ik} t_i^k,
    1+H = ∏ V_i,     V_i = (1−p_i t_i+t_i²)(1+c_i t_i).

On any fixed disk |z|≤r, |t_i|≤(r/(i+1)^10)^{N_i}. The f are bounded by b_i (use sin θ≥2θ/π), and for i≥1 the term |R_i t_i| is bounded by (r/i^10)^{N_i}. Thus both products converge locally uniformly by summable bounds on their deviations from 1. This allows zeros of individual factors. H is an admissible trial symbol zG′ for an entire G by integration of H/z.

The sine addition law gives f₀=1, f₁=p, f_{k+2}=p f_{k+1}−f_k, f_{b−2}=1 and f_{b−1}=0 within each digit. Consequently A_i(1−p_i t_i+t_i²)=1+t_i^{b_i}. Since t_i^{b_i}=R_{i+1}t_{i+1}, regrouping gives

    B = A(1+H) = ∏ (1+R_i t_i)(1+c_i t_i).

For i<n the finite formula has the extra factor 1+t_{n−1}^{b_{n−1}}, which tends locally uniformly to 1. Lean proves the algebraic steps in carry_step and carry_product for arbitrary commutative rings.

## Global sparsity and growth

The support S of A consists exactly of mixed-radix integers with digits 0 through b_i−2, by unique representation and strict positivity. Below N_m its density is ∏_{i<m}(b_i−1)/b_i=3/(m+3). For arbitrary cutoffs, fixing m first, the low m digits restrict every complete block of length N_m to this fraction. Taking a limsup then m→∞ proves density zero. The reciprocal sum still diverges. The block [N_m,N_{m+1}) contains (b_m−2)·3N_m/(m+3) allowed integers, each contributing at least 1/N_{m+1}.

The lower order is infinite. For 2(i+1)^10 ≤ r < 2(i+2)^10 the term at N_i gives A(r)≥2^{N_i}; log N_i grows faster than log r. Each A_i has nonzero zeros (it is a nonconstant polynomial with constant term 1), all at radius (i+1)^10 by the factor identity. The radii are distinct.

## Which rows survive?

Write a_n, h_n and B_n for coefficients. Every digit of the product for B is at most 2, hence allowed. Thus at every n outside S the *same* earlier vector satisfies Σ_{v<n} h_{n−v}a_v=0. At N_i the coefficient of B is (R_i+c_i)x_i=(N_i+1)a_{N_i}, exactly as required.

In fact n a_n ≤ Σ_{v<n}|h_{n−v}|a_v for every n. Off S and at zero this is immediate. For positive n in S take its highest nonzero digit i. Because V_j has degree at most 3 in its own digit, h_{N_i}=(c_i−p_i)x_i. If i≥1, Bernoulli gives

    R_i ≥ (1+N_i/i)^10 ≥ N_i^5 ≥ 4 b_i N_i

using N_i≥max(4,i²) and b_i≤2N_i. Therefore |c_i−p_i|≥2 b_i N_i. Decreasing digit k by one gives a_n/a_{n−N_i}≤2x_i by the recurrence and positivity. The single shift N_i suffices since n<b_i N_i. At i=0 only n=1,2 occur; h₁=√2 and a₁=√2, so shift 1 suffices for both. Thus the same witness passes the absolute transport tests as well.

## A four-coefficient obstruction

For distinct places u=N_i and v=N_j, both A and B factor across the rectangle 0,u,v,u+v. The first three B coefficients agree with A+DA. At the fourth,

    B_{u+v} − (1+u+v)a_{u+v} = uv a_u a_v > 0.

This holds for every pair, however far out. More generally for the coefficient rectangle s,s+u,s+v,s+u+v of A with entries a,b,c,d, let Δ_A=ad−bc. If B=A+DA, then

    (s+1)(s+u+v+1)Δ_A − Δ_B = uv bc.

The last identity (Lean euler_minor_identity) needs no rank assumption. It gives a direct test for joint near-factorization. The missing implication would be to force a violation for a genuine candidate, where the actual B coefficients are fixed by the same entire symbol. Arbitrary sparse supports need not contain even one such nondegenerate rectangle. This argument rules out the product model only.

**Verification scope.** The four algebraic declarations in Erdos517/Carry.lean are formal. The analytic construction, mixed-radix arguments, and applications to coefficients here are written proofs.
