# Arbitrary Probability Reversals and Prescribed Rankings in Fair Coupon Collection

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25666012) · MIT License

Combinatorial proofs for fair coupon collection. We enumerate actual
draw words, count cyclic matchings and disjoint unions, and prove
the exact comparison for the 164-vertex example at every draw count.
We also formalize deletion and reinsertion bounds for support events.

The finite probability comparisons use integer cross multiplication
with positive denominators. The asymptotic theorems are not covered.

Run lake build with the pinned toolchain. Solution.lean contains the proofs.
Challenge.lean supplies statements with holes for the independent Comparator
check. Both modules import only Std. Theorems are mapped to line numbers
in the original files and both public modules in theorems.json.
The GitHub Actions workflow requests a full Palomar mechanical preflight.
A run is not a formal registry submission.
