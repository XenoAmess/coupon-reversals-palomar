# Arbitrary Probability Reversals and Prescribed Rankings in Fair Coupon Collection

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25666012) · MIT License

Analytic lemmas supporting the fair coupon collection manuscript.
They include cycle weights, log comparisons for the simultaneous
construction, the root parametrization, a logarithmic zero bound
on a compact interval and a perturbed Rolle argument.

This snapshot checks auxiliary analytic results. It does not
certify the saddle point estimates or the three main theorems.
The distinct combinatorial snapshot is preserved at
https://github.com/XenoAmess/coupon-reversals-palomar/tree/00aa7d866284bba85523f63115d55b96a9cf11ae

Run lake build with the pinned toolchain. Solution.lean contains the proofs.
Challenge.lean supplies statements with holes for the independent Comparator
check. Both modules import the pinned Mathlib modules. Theorems are mapped to line numbers
in the original files and both public modules in theorems.json.
The GitHub Actions workflow requests a full Palomar mechanical preflight.
A run is not a formal registry submission.
