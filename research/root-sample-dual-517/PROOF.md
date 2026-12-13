# Root-sample dual transport across actual repair supports

2026-12-12. WRITTEN supporting theorem and exact finite-jet obstruction, not a resolution. Lean scalar candidates are not kernel-verified.

## Scan, spec, and gap ledger

Canonical AGENTS.md from Svyable/formal-conjectures main blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact problem blob 41f277cb76d31a525d257cbb79e27149207ec11a, and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb were read. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3 (tree f4a61b0ca311f85180abf880bcb8e54c13759479); the root has no separate AGENTS.md. The target is the full Erdos517.erdos_517: strictly increasing n_k, n_k/k tending to infinity, every coefficient nonzero, HasSum at each complex z, every fiber infinite. Subtract a hypothetical finite-fiber value, factor its zeros with multiplicities, remove an initial monomial, normalize the nonzero constant, and integrate the logarithmic derivative of the zero-free quotient to write F=P exp G, P(0)=1, G(0)=0. These operations preserve zero upper Taylor-support density; strict increase makes this equivalent to the Fabry condition by counting at supported degrees and between them. The converse counterexample reduction is immediate for a nonpolynomial normalized F with zero upper density and finitely many zeros.

Reviewed own main tree and open PRs through #53. In particular #49 supplies a Poisson contraction from top-gap moments, #44–47 analyze finite repair windows, #51–52 use elimination transport, and #53 couples clipping and tail variance. Its general CI passed but the dedicated scalar audit at 49017841739 failed in variance_inversion, with an unresolved implicit type at line 22; this branch neither imports nor inherits that candidate. This attack uses the Poisson mechanism with a different target: evaluate the omitted Taylor tail at the actual section roots and use exact finite logarithmic moments plus the *remaining* logarithmic tail to control their geometric mean. No outside literature or external claims consulted. The decisive open gap is to force a violation on a common sequence of cutoffs/radii for one fixed F, rather than from isolated finite jets. No premise of GRH or Borel independence is needed.

## 1. Setup and exact block-frame contraction

Let F=P exp G be normalized as above, with coefficients a_m and g_m respectively for F and G. Fix an exact section T_n of degree n>=1 with a_n!=0 and a_(n-1),...,a_(n-h)=0, where 0<=h<n. List all n roots alpha_i with multiplicity; all are nonzero since T_n(0)=1. Put R=max |alpha_i|>0 and x_i=alpha_i/R. Reversal at the exact degree, followed by the formal log expansion of the normalized reversal prod(1-alpha_i z), gives sum_i x_i^j=0 for 1<=j<=h. This is an exact identity: the reversal has zero coefficients through h and hence so does its log, whose j-th coefficient is -sum_i alpha_i^j/j.

For each x in the closed unit disk, use the probability measure on the circle with density (1-|x|^2)/|e^(i theta)-x|^2 if |x|<1, with respect to normalized angle measure, or the unit point mass at x when |x|=1. Expanding the two geometric series gives its moments integral z^j = x^j for j>=0, including total mass one. Thus for p(z)=sum_(j=0)^h c_j z^j, Cauchy-Schwarz gives |p(x)|^2 <= integral |p|^2 dmu_x. Averaging these measures over the x_i kills all nonzero Fourier frequencies of magnitude <=h by the preceding moment cancellation and conjugation. Hence

    (1/n) sum_i |p(x_i)|^2 <= sum_(j=0)^h |c_j|^2.                 (1)

Boundary roots are covered by point masses, and h=0 is included. For a subset I of d>0 root indices, the corresponding mean is bounded by n/d times the right side. This holds for repeated roots as separate indices.

Fix r>R and t=R/r. Given any support S of nonnegative integer exponents, partition it greedily: take its least element b, put all remaining exponents in [b,b+h] in this block, then repeat. Empty S gives capacity zero. Write

    K(S;t,h) = sum_(block starts b) t^(2b).

For a power series A(z)=sum_(m in S) c_m z^m with sum |c_m|^2 r^(2m) finite, the normalized sample norm of each block at the alpha_i is at most t^b times the weighted coefficient norm of that block, by applying (1) to coefficients c_(b+j) r^(b+j) t^j and multiplying evaluations by x_i^b. Triangle inequality over blocks and Cauchy-Schwarz give

    (1/d) sum_(i in I) |A(alpha_i)|^2
      <= (n/d) K(S;t,h) sum_(m in S)|c_m|^2 r^(2m).                 (2)

The first starting degree J and spacing >=h+1 of successive starts imply

    K(S;t,h) <= t^(2J)/(1-t^(2(h+1)))                             (3)

for nonempty S. All series converge: the energy assumption gives absolute uniform convergence on |z|<=R by Cauchy-Schwarz against the geometric series; the block capacities are summable by (3), so passage from finite block sums in (2) is justified. The support in (2) can be the actual infinite support, not just a count or an arbitrary fixed horizon. Greedy starts dominate the corresponding starts of any contiguous partition with span <=h by induction, so the greedy capacity is at most that of any such partition (and uses no more blocks). No independence used.

## 2. Exact root-sample dual inequality

For any nonempty subset I avoiding the zeros of P, put

    P_I = exp((1/d) sum_(i in I) log|P(alpha_i)|),
    mu_m^I = (1/d) sum_(i in I) x_i^m,
    L_I = Re sum_(m=1)^n g_m R^m mu_m^I,
    B_I(t) = sum_(m>n) |mu_m^I|^2 t^(2m),
    E_G(r) = sum_(m>n)|g_m|^2 r^(2m),
    E_F(r) = sum_(m>n)|a_m|^2 r^(2m),
    K_F = K({m>n:a_m!=0};t,h).

The finite log coefficients are exactly known from the section and the finite zeros: if beta_j lists the roots of P with multiplicity, then
    m*g_m = sum_j beta_j^(-m) - sum_i alpha_i^(-m),   1<=m<=n.
Indeed log F=log P+G near zero; log T_n and log F agree through n by the formal log series. There is no approximate matching of roots. Subsets I need not be the exact escaping set, but choosing escaping roots avoids the finite zeros. For large sections of a finite-fiber candidate such roots exist (the usual local uniform convergence and root-count stability on a circle around all zeros). If no such subset exists, this theorem makes no assertion at that cutoff.

Cauchy-Schwarz gives the exact one-functional estimate
    Re sum_(m>n) g_m R^m mu_m^I >= -sqrt(B_I(t) E_G(r)).
The series converges absolutely as above. For each interval [b,b+h], the sample mean as a linear functional in the coefficients of a polynomial times x^b has squared norm at most n/d by (1) and Cauchy-Schwarz. In particular sum_(m=b)^(b+h)|mu_m^I|^2 <= n/d; insert the conjugated moment vector itself into the inequality to see this, with the zero vector trivial. Consequently
    B_I(t) <= (n/d) t^(2(n+1))/(1-t^(2(h+1))).                     (4)
A sharper variant restricts B_I and the block cover to the actual support of G above n.

At every section root alpha_i, the actual tail A=F-T_n equals F. For i in I this is nonzero. The geometric mean of |F(alpha_i)| is
    P_I exp(L_I+Re sum_(m>n) g_m R^m mu_m^I).
It is at most the RMS of these values by AM-GM (equivalently, concavity of the real log). Applying (2) to the actual tail yields

    P_I exp(L_I) <= sqrt((n/d) K_F E_F(r)) exp(sqrt(B_I(t) E_G(r))).  (5)

Together with (4) this is the explicit root-sample inequality. This proof uses the actual infinite tails; no estimate of a finite jet alone substitutes for them. If F is transcendental, E_F>0 and K_F>0. More generally the chosen I already implies the omitted tail cannot be identically zero.

Define A=log(P_I)+L_I - (1/2)log((n/d)K_F E_F(r)). Whenever A>0, (5) gives
    B_I(t) E_G(r) >= A^2.                                       (6)
In particular if B_I=0, positive A is impossible; otherwise E_G>=A^2/B_I. This is a deterministic exponential-in-gap repair pressure. If J is the next supported degree, using (3) in (5) yields
    J log(r/R) <= log(sqrt(E_F(r))/P_I)-L_I
                    +(1/2)log(n/d)-(1/2)log(1-t^(2(h+1)))
                    +sqrt(B_I(t) E_G(r)).                       (7)
All quantities are on the same radius r with the actual root data from n. Unlike the clipping theorem this subtracts the exact finite logarithmic jet, and replaces its full log variance by an exponentially weighted high-tail cost. It does require r>max section root modulus, a serious additional constraint. It is a supporting inequality, not an unconditional conclusion.

## 3. Sharpness and an exact simultaneous suppression wall

For a regular p-packet at radius one, h=p-1, take a finite coefficient array at degrees multiples of p with normalized coefficients proportional to t^m. There is one exponent per block and all sample vectors are identical up to the coefficient multiplier, so equality holds in (2) and in the scalar dual Cauchy-Schwarz. Without low-moment cancellation, the one-point packet x=1, h=1, t=3/4, and coefficients 1,1 at degrees 0,1 has sample square 49/16>2, falsifying the contraction.

More stringent genuine entire controls: exp(-sum_(j=1)^K z^(pj)/j) agrees with 1-z^p through degree Kp, with coefficient 1/(K+1) at (K+1)p, by subtracting the log tail of 1-w, w=z^p. Its values at all p section roots are exp(-H_K), while the high logarithmic energy at r>1 includes sum_(j=2)^K r^(2pj)/j^2. Thus the next repair degree can be arbitrarily distant, but that log tail must be retained.

In fact arbitrary simultaneous suppression is possible even for a fixed exact sparse jet with a fixed first Taylor coefficient 1. Let T be any nonconstant polynomial with T(0)=1, e.g. 1+z+z^n (n>=2), and M>=deg T arbitrary. Let H0 be the Taylor polynomial of log T through M. For any real c>=0 choose a polynomial Q of degree < the number of distinct roots of T by Lagrange interpolation with
    Q(alpha)=-c/alpha^(M+1)
at every distinct root. Explicitly Q is the sum of these values times prod_(beta!=alpha)(z-beta)/(alpha-beta). All denominators are nonzero. Then F_c=exp(H0+z^(M+1)Q) is zero-free entire and agrees with T through M. Yet at *every* section root F_c(alpha)=exp(-c)exp(H0(alpha)). Thus the geometric sample mean can be suppressed by an arbitrary common factor while retaining the entire fixed sparse jet and arbitrary blank windows. The added exponent polynomial has at most as many terms as distinct roots of T. No claim about the Taylor support of F_c after M is made. These are families of zero-free functions, not a fixed-F Fabry counterexample. This rules out replacing the high log tail in (5) by any lower bound on the geometric sample mean depending only on the locked finite jet.

## 4. Certification and residual

Exact rational regression source check.js uses the cyclic packet orthogonality identity, not approximate complex roots. An equivalent BigInt rational replay in the tool runtime passed {"block":945,"subset":945,"mean":945,"geometric":945,"sharp":21,"locked":60,"negative":1,"jet":324}. Dedicated CI must run the committed checker itself; we do not claim byte-for-byte local Node replay. RootSample517.lean contains candidate scalar finite Cauchy-Schwarz, geometric budget identity and square inversion. Local Lean and Lake are unavailable; no kernel or axiom result is claimed. The analytic identities and interpolation proof are written. The required next bridge is to show that for one fixed hypothetical zero-density F, some n,h,r,I yield positive A and B_I(t) E_G(r)<A^2, or derive a different contradiction. The support-only and finite-jet shortcuts are explicitly excluded. No priority, submission, or solved-status claim.