# Arbitrary Probability Reversals and Prescribed Rankings in Fair Coupon Collection

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25666012) · MIT License

Uniform coefficient ratio bound in Section 7.2 for all
    draw counts above the rounded threshold. The two kernels use
    Taylor coefficients of the trace products, including the midpoint.

The proof groups terms by support size and compares
    surjection counts. It does not claim the remaining signed sum
    is positive or bound the number of reversals.

Run lake build with the pinned toolchain. Solution.lean contains the proofs.
Challenge.lean supplies statements with holes for the independent Comparator
check. Both modules import the pinned Mathlib modules. Theorems are mapped to line numbers
in the original files and both public modules in theorems.json.
The GitHub Actions workflow requests a full Palomar mechanical preflight.
A run is not a formal registry submission.
