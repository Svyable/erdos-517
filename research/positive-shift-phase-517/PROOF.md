# Positive shift kernel: one-circle phase transport

**WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.** 2026-12-13.

## Specification and gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a before research. Own PR inventory through #92; read #92 proof at 0fafd31f446a7eb6804fba66c3fd3389daa377ac, dedicated workflow 49187314386 and ordinary 49187314318 both succeeded (finite Lean declarations only). Reviewed #6/#13/#41/#47-50/#71-74 for earlier moment, Fourier and convolution routes. Isolated branch created after rechecking inventory. No external research or GRH assumptions.

Apex unchanged: strictly increasing natural n_k with n_k/k tending to infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for each complex z imply every complex fiber infinite. Existing written reduction: subtract the finite-fiber value, remove initial power, normalize constant, factor remaining finite zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude nonpolynomial F=P exp G of zero upper Taylor-support density; conversely such F is a counterexample at zero. No new kernel certification of that reduction.

Ranked gaps: (1) actual support density contradiction for the same fixed F; (2) turn mandatory logarithmic oscillation into actual support recovery, without fixed disk growth bounds; (3) replace the approximate differential translation by an exact *positive* translation kernel on an inward strip, with only one-circle modulus data, and bound its off-strip angular mass. This cycle attacks (3). Unlike #90-92, the new criterion is on signs of normalized values on an inward rectangle, not sup norm of the log or curvature on a complex disk. It is an alternative criterion, not a claim of uniformly sharper estimates. The probability law is an explicitly constructed finite product of translation weights; no assumption of independence of any coefficients, moduli, phases, or mathematical data. The infinite limit is proved directly using finite laws, not an assumed infinite probabilistic representation.

## 1. Exact positive kernel with no outer radial cost

Let F be nonzero entire with infinite actual Taylor support S, z0 nonzero with F(z0)!=0, r=|z0|, c real, y>0, K(v)=F(z0 exp v)/F(z0) exp(-(c+i y)v). Define
    I={n in S: |n-c|<=y}, k=|I|, h=pi/y, B=h k,
    V=pi^2 sum_(n in S, |n-c|>y) 1/(n-c)^2.
Here V is finite and positive; B may be zero. For every n in I define the averaging operator
    A_n K(v)=[K(v-h)+a_n K(v)]/(1+a_n),
    a_n=exp(-h(n-c)).
The weights are positive and sum to one. On exp((m-c-i y)v), the multiplier is [a_n-exp(-h(m-c))]/(1+a_n); it vanishes at m=n. For every n in the far set S minus I define t_n=pi/|n-c|, C_n=cosh(y t_n), and
    D_n K(v)=[C_n K(v)+(K(v+i t_n)+K(v-i t_n))/2]/(1+C_n).
Again the weights are positive and sum to one. At the frequency m=n the averaged exponential multiplier of the two imaginary shifts is cos(t_n(n-c-i y))=-cosh(y t_n), giving zero. These formulas include the near index n=c without a division by zero; all far denominators are nonzero.

For finite J subset of the far set, take the product of all A_n and the D_n for n in J. The translations commute. Equivalently it is expectation of K(v+X+iY_J) for the explicitly specified finite product law: X is the sum of inward increments 0 or -h with probabilities a_n/(1+a_n) and 1/(1+a_n), respectively; Y_J is the sum of symmetric increments 0, +t_n, -t_n with probabilities C_n/(1+C_n), 1/[2(1+C_n)], 1/[2(1+C_n)]. Thus -B<=X<=0 deterministically. This is an auxiliary law for an algebraic positive operator, not a stochastic premise about F. Its horizontal atom at zero satisfies
    Pr(X=0)>=exp(-a k), a=log(1+exp(pi)),
because exp(-h(n-c))>=exp(-pi) on I.

For real s, cosh(s t)<=exp(s^2 t^2/2) follows termwise from (2j)!>=2^j j!. Hence the vertical exponential moment satisfies
    E exp(s Y_J)<=exp(s^2 V/2).                              (1)
The product formula follows by finite summation of the explicitly chosen weights. For any Taylor cutoff N including all supported terms <=N in I union J, the product annihilates the normalized Taylor polynomial K_N exactly. At v=0 the difference between K and K_N on -B<=x<=0, t real, is bounded by
    |K(x+i t)-K_N(x+i t)|
     <= e^(max(c,0) B+y t) sum_(m>N)|[z^m]F| r^m/|F(z0)|.
Since the last sum tends to zero by absolute convergence of the entire series, (1) proves
    E K(X+iY_J) -> 0                                        (2)
as J exhausts the far support. No growth bound at any larger radius or uniform angular truncation on an unbounded domain has been assumed. The convergence of this expectation is all that is needed; an infinite product law is not required. The same proof works at any translated center with the corresponding fixed radius data.

## 2. Exponential angular tail and a sign test

For delta>0, (1) gives Pr(|Y_J|>delta)<=2 exp(-delta^2/(2V)): apply the exponential Markov inequality with s=delta/V to each sign. If delta>=y V, then
    E[e^(y Y_J) 1_(|Y_J|>delta)]
        <=2 exp(y delta-delta^2/(2V)).                       (3)
For the positive tail, bound e^(yY) by e^(sY-(s-y)delta) at s=delta/V>=y and use (1). For the negative tail, use e^(yY)<=e^(-y delta) and the same ordinary tail bound. These are uniform over every finite far subset.

Assume F is zero-free on the circle of radius r. Put L=log(M_F(r)/m_F(r))>=0, where M_F and m_F are the maximum and minimum moduli on that circle. By the maximum modulus principle, throughout the inward strip
    |K(x+i t)|<=exp(L+max(c,0)B+y t), -B<=x<=0.
On x=0 and |t|<=delta, |K(i t)|>=exp(-L-y delta). Fix 0<gamma<=1. Suppose
    Re K(x+i t)>=0   for -B<=x<=0, |t|<=delta,
    Re K(i t)>=gamma |K(i t)|   for |t|<=delta.              (4)
These conditions constrain the normalized phase, not the magnitude of the log on a disk. The second is just a fixed phase cone on the original circle. The finite law's nonnegative central contribution is at least
    gamma exp(-L-y delta-a k) [1-2 exp(-delta^2/(2V))]
by retaining only X=0. Its negative exterior contribution is at most
    2 exp(L+max(c,0)B+y delta-delta^2/(2V))
by (3). Take (2)'s limit. Whenever delta>=y V and delta^2/(2V)>=log 4, the bracket is >=1/2; therefore
    delta^2/(2V) <= 2 L+2 y delta+max(c,0)B+a k+log(4/gamma). (5)
This is an exact written obstruction for the actual support and actual entire F. If V=0 (finite support contained in I), the central expectation is strictly positive by its horizontal atom and (4), contradicting exact annihilation directly. Formula (5) is a *one-circle* growth/phase inequality: no values of F at radius greater than r enter its magnitude cost, and no local curvature bound is needed. If it fails, either the inward rectangle contains a point with negative real normalized value, or the original angular arc fails the phase cone. In the zero-free exterior, these are statements about the continuous phase of the actual log, not just coefficient phases.

## 3. Upper support density and forced phase reversal

Let rho=limsup_(x->infty) A(x)/x for A(x)=#{n in S:n<=x}. Set sigma=sum_(n in S) 2y/(y^2+(n-c)^2). Then
    k<=y sigma, B<=pi sigma, y V<=pi^2 sigma.                 (6)
For near terms each summand is >=1/y. For far terms 1/(n-c)^2<=2/(y^2+(n-c)^2); sum proves the last inequality. For any rho'>rho choose A(x)<=rho' x+D0 with D0 finite. The shifted count A_c(t)<=A(t+|c|) and the elementary integral of the Lorentzian kernel give
    sigma<=pi rho'+2(rho'|c|+D0)/y.                         (7)
Explicitly write sigma as integral_0^infty 4yt A_c(t)/(y^2+t^2)^2 dt by integrating each summand from its distance to infinity and summing nonnegative terms. Substitution t=y tan theta integrates the term in t^2 to pi; substituting y^2+t^2 integrates the term in t to 2/y.

Consider a sequence y->infinity with |c|<=C y, zero-free circles, and limsup L/y<=H<infinity. Use fixed delta>0 and gamma>0 and suppose (4) on every member's own inward rectangle of width B. Then
    rho >= min(1, delta/pi^2,
        delta^2/[2 pi^2(2 H+2 delta+pi C+a)])/(pi+2C).       (8)
To verify, take a subsequence where sigma tends to its finite liminf s0 (bounded by (7)). If s0>=1 or s0>=delta/pi^2, the weaker asserted minimum is already established by (7). Otherwise eventually sigma<1 and yV<=pi^2 sigma<delta. Also V=O(1/y), so delta^2/(2V)>=log 4 eventually. Divide (5) by y and use (6): delta^2/(2 pi^2 sigma)<=2 L/y+2 delta+(pi C+a)sigma+log(4/gamma)/y. The right side is bounded, so s0>0; taking limits proves the remaining bound since s0<=1. Send rho' down to rho in (7). This gives actual upper density, not lower density or weighted occupancy. In particular under Fabry sparsity B->0, yV->0; if L=O(y), the phase conditions cannot hold for any fixed delta at all sufficiently large members of the sequence. The angular tail cost divided by y diverges, while all other terms stay bounded.

For F=P exp G beyond its finite zeros the circle is zero-free. The relevant normalization can use the actual logarithmic derivative lambda=z0 F'(z0)/F(z0)=c+i y. A simple sufficient condition for L/y bounded is sup_theta |Im(zF'(z)/F(z))|<=C1 y on the same circle: derivative of log|F(r exp(i theta))| is -Im L(z), so L<=2 pi C1 y. No claim is made that all such phase centers have bounded c/y or satisfy (4). The previous slit-plane argument obtains large imaginary slopes at fixed c, not this comparability to the angular maximum. The new conclusion does not depend on #92's fixed-disk bound log M_K(R)=O(log y); it trades that hypothesis for a same-circle oscillation bound and a sign condition on a shrinking inward rectangle. Neither condition is inferred from entireness alone.

## 4. Adversarial controls and remaining gap

Genuine zero-free F=exp(z^m) at z0^m=i y/m has actual slope i y, L=2y/m, c=0. On the original circle the continuous normalized phase is (y/m)(cos(m t)-1). Starting at zero, it crosses -pi/2 for sufficiently large y in every fixed positive angular arc; thus (4) fails without any radial movement. This calibrates the phase obstruction in a family with arbitrarily small positive support density 1/m, and shows why a one-circle oscillation bound alone cannot give a density contradiction.

For arbitrary integers d,L0>=1 let F=exp(-sum_(j=1)^L0 z^(dj)/j). The formal log of 1-z^d shows that the coefficient at d is -1, the degrees d+1 through d L0 vanish, and the next coefficient at d(L0+1) is 1/(L0+1). These are actual zero-free entire functions with exact arbitrarily long concentrated blank windows, not finite polynomials or a Fabry counterexample. At z0=r exp(-i pi/(2d L0)), as r increases, the top log monomial is i r^(d L0)/L0. The actual slope has y=d r^(d L0)(1+o(1)), c=o(y), and circle oscillation L=O(y). For any fixed small t with cos(d L0 t)<1, the continuous normalized phase on x=0 has value (r^(d L0)/L0)(cos(d L0 t)-1)+O(r^(d(L0-1))(1+|t|)), tending to minus infinity; it starts at zero and hence leaves the cone. Thus even locked zero-free jets with arbitrarily long gaps can satisfy the needed modulus bound while violating the phase premise. The family varies with d,L0; no assertion of a globally sparse counterexample or of an infinite nested construction here.

Residual: prove a new constraint on normalized phase sign changes on the actual shrinking inward rectangle from the Hankel/nested-section equations, or derive a lower bound on actual density from the repeated phase reversals forced by (5). The exact positive measure has removed complex disk growth and differential-operator conditioning but not the need to control the phase. No GRH transfer theorem, external source, or independence hypothesis about F is used. The finite factor kernels, positive mass and scalar bridge are Lean candidates; the analytic result is written, not kernel-certified. Local lean/lake absent. Exact finite rational replay and named standard-axiom audit gated in separate CI. No merge, publication, priority claim or solved-status change.
