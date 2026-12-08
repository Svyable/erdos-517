# Erdős 517, finite-order case

A Lean 4 proof (Lean v4.35.0-rc2, Mathlib v4.35.0-rc2) of Pólya's theorem: a lacunary entire series
with nonzero coefficients, Fabry gaps and finite order takes every complex value infinitely often.
This is the finite-order case of Erdős Problem 517 (https://www.erdosproblems.com/517), which is open
in general. See NOTES.md.

    lake build

## Finite lower order

`Erdos517.erdos_517.variants.finite_lower_order` matches the statement proposed in
[Formal Conjectures #9698](https://github.com/google-deepmind/formal-conjectures/pull/9698)
and credited there to [Sons (1970), Corollary 5](https://doi.org/10.1112/plms/s3-21.3.525).
Only a fixed power-exponential bound on arbitrarily large circles is required.
If there are finitely many preimages, factor `f-w=P exp q`. On each sufficiently large
good circle `|P| ≥ 1`, so the maximum-modulus principle bounds `Re q` on its disk.
Borel–Carathéodory and Cauchy estimates force high derivatives of `q` to vanish.
The resulting polynomial differential equation contradicts arbitrarily wide gaps.
This still does not cover the unrestricted Erdős problem.
