# Significant coefficient transport and shared-shift defect

Scope: supporting lemmas, not resolution of Erdős 517. Base b7cc11a5ef24250751fb1aa33d945bf87051e799; AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c. No external proof search.

## Specification and backward gap ledger
Original target: for strictly increasing n : Nat → Nat with n(k)/k → infinity, nonzero a : Nat → Complex and f(z)=sum a(k) z^n(k) on all Complex, every fiber {z | f(z)=w} is infinite. Use Defs.lean and Main.lean, unchanged. Suppose a finite fiber, F=f-w=P exp G; finite order and Fejer support are already excluded. The written Significant.md argument requires (i) selection of non-summable good radial increments, (ii) pruning with analytic small-tail and log-modulus control, (iii) quantitative Mahler charge, (iv) selection of one tag per dyadic bin and column multiplicity estimates, (v) summation transfer to weighted significant support. This branch attacks (i), (v), and the independent common-symbol wall. The local analytic estimates and actual column multiplicities remain open as formal obligations. No hypotheses are silently supplied by the Lean statements.

Good increment: for nonnegative delta and e with sum delta divergent and sum e finite, retain delta(i+1) iff e(i) <= delta(i+1) and delta(i) <= 2 delta(i+1). Bad increments obey delta(i+1) <= retained + e(i) + delta(i)/2. Summing gives the finite budget and hence divergence, including zero increments. Instantiate e(i)=1/(i+1)^2 after discarding an initial prefix. The comparison works even if increment sequence is highly irregular.

Charge transport: a nonnegative row lower bound r(i) is paid by a summable local error e(i) and finitely many nonnegative column charges w(i,j), j<cut(i). If every partial column sum is bounded by summable b(j), then r is summable. Enlarge each finite rectangle to K=sum cut(i), exchange the two finite sums, and compare to the two convergent series. Use zero extension of the actual charge outside each window. This supplies the summation implication in the written proof once the genuine row and column estimates are established, not an unconditional weighted-support theorem.

## Common shift: hits versus misses
Write degree-indexed coefficients a, including zeros. In the normalized zero-free case the exact equation D F = H F, H=zG', is n a_n=sum_{j<n} h_(n-j) a_j. For positive d define R_i as the row after subtracting h_d a_i. Let A be any finite collection of lower endpoints (typically i+d supported), and B any finite collection with a_(i+d)=0. Write x_i=a_i, y_i=(i+d)a_(i+d), X=sum_A |x|², Z=sum_B |x|², Y=sum_A |y|². If X>0, then

    Z Y <= (X+Z) (sum_A |R_i|² + sum_B |R_i|²).

Proof: the same h_d occurs in every row. Put R_i=y_i-h_d x_i. On B, R_i=-h_d x_i. On A, |y_i| <= |R_i|+|h_d x_i|. Multiply the squared triangle bound by X Z and use (X |R_i|-Z |h_d x_i|)^2 >= 0. Sum over A and cancel X. No phase or independence assumptions. The generic hit_miss_pressure lemma also applies to the residual after a single shift in the actual two-sided Laurent equation for P exp G, once the analytic row is connected; common_shift_pressure is the one-sided coefficient version.

Interpretation: if both hit and missing shifted rows carry comparable prefix energy, a lone common shift cannot explain the occupied rows; the other signed shifts must supply at least a fixed fraction of their derivative energy. Repeated-difference rectangles contribute hit rows, whereas missing translates impose the complementary cancellation. This is an exact necessary inequality, not yet a contradiction: the remaining shifts may supply this energy.

Controls: a monomial shift with no misses gives Z=0; the bound is vacuous and must be. Real two-row example x=(1,1), y=(2,0), h=1 has X=Z=1, Y=4, residual=(1,-1): equality. General equality occurs when hit y is proportional to x and h is the least-squares scalar over hits and misses. An arbitrary concentrated zero-free function exp(c z^d) can make the missing-translate energy zero on its actual lattice, so no uniform Z/X bound is implied by sparsity. No claim that Fabry forces the shift pressure to exceed a global upper bound.

## Verification and remaining target
Candidate declarations: good_level_budget, good_level_nonsummable, charge_transport, hit_miss_pressure, common_shift_pressure. Reproduce: lake env lean -DwarningAsError=true Erdos517/SignificantShift.lean; inspect the five transitive axiom lists. Exact-head workflow checks immutable checkout and allowed axioms. Until CI completes, mark the Lean file candidate. The stronger analytic theorem in Significant.md remains written, not certified. The decisive mathematical gap is to control the total remaining-row energy on enough actual significant rectangles and missing translates simultaneously for the same entire symbol. No claimed resolution, no external submission.

## Two-shift rectangle commutator (next spec revision)
Take s,u,v natural, u,v positive and unequal. Let a,b,c,d be coefficients at s,s+u,s+v,s+u+v, respectively, and p=s+u, q=s+v, r=s+u+v. Define the four remaining-row residuals R_u=p b-h_u a, R_v=q c-h_v a, T_v=r d-h_v b, T_u=r d-h_u c. The exact identity is

    (p-q) b c = a(T_v-T_u) + c R_u - b R_v.

It is obtained by expanding and canceling both occurrences of r d and both products of the shared symbols with coefficients. In particular, d may be zero. If b,c are nonzero, p!=q, the four residuals cannot all vanish. Taking absolute values and applying the four-term Cauchy inequality gives

    |u-v|² |b c|² <= (2|a|²+|b|²+|c|²)
                           (|T_v|²+|T_u|²+|R_u|²+|R_v|²).

The Cauchy inequality is the sum of the six squared pair minors of (|a|,|a|,|c|,|b|) and the four residual magnitudes. The same common coefficient h_u or h_v must be used in both corresponding rows; choosing an independent symbol per row destroys the obstruction. The formal common_rectangle_energy specializes the algebra to the full signed one-sided convolution; arbitrary two-sided rows work via the abstract identity with the actual residuals. For d=0 the top missing row still contributes, not a fictitious coefficient. Scaling a_j by rho^j and h_j by rho^j preserves the recurrence, so it holds on every positive radius independently. A positive control is p=q (no defect), a negative control is exp(z), for which the other shift contributions necessarily pay the defect for unequal shifts, and no sparsity conclusion follows merely from the inequality. This does not bound the summed residual energy over actual rectangles: to reach #517, choose rectangles from significant coefficient blocks with weighted incidence and prove the competing upper bound from the same entire logarithmic derivative. The exact row theorem and all its assumptions are retained; no assumption of independent errors.
