# Arbitrary Probability Reversals and Prescribed Rankings in Fair Coupon Collection

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25666012) · MIT License

Auxiliary proofs for fair pair sampling on disjoint unions of even cycles.
They include a support criterion, variation diminution, cycle recurrences,
switch identities, count budgets and the finite 164-vertex example at the
level of integer coefficient arrays.

The main probability and asymptotic theorems are not fully formalized.
In particular the recurrence checks for the finite example do not by
themselves identify the coefficients with the draw probabilities.

Run lake build with the pinned toolchain. Solution.lean contains the proofs.
Challenge.lean supplies statements with holes for the independent Comparator
check. Both modules import only Std. Theorems are mapped to line numbers
in the original files and both public modules in theorems.json.
The GitHub Actions workflow requests a full Palomar mechanical preflight.
A run is not a formal registry submission.
