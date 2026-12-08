# Weighted recurrence obstruction

Research note, not a solution. Normalize a zero-free entire F=e^g with F(0)=1 and g(0)=0. Write a_n=[z^n]F and c_k=k[z^k]g. Then n a_n=sum_{k=1}^n c_k a_{n-k}.

At a nonzero degree N preceded by a gap of length D (previous nonzero degree N-D), for any r>0,

    N |a_N| r^N <= mu(r) sum_{k>=D} |c_k| r^k,

where mu(r)=max_n |a_n|r^n. This follows by the triangle inequality and the vanishing of a_{N-k} for 1<=k<D. In particular if N is a central index at r,

    N <= sum_{k>=D} |c_k|r^k.

For any R>r, Cauchy's estimate for z g'(z) gives

    N <= M(R,z g') (r/R)^D / (1-r/R).

This is an exact gap-sensitive necessary condition. For fixed lambda>1 it implies D log lambda <= log M(lambda r,z g') - log N - log(1-1/lambda).

Limitations: central indices need not encounter large preceding support gaps; and the outer maximum of g' is uncontrolled for infinite lower order. Thus this does not settle the conjecture. The polynomial factor can be handled by the recurrence Q F'=(Q'+Qg')F, but no corresponding general bound is claimed here. No novelty or independent verification claimed.
