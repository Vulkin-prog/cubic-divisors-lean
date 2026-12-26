# Mathematical and implementation changes

## Source and scope

The 25 preliminary checks in `CubicDivisors.Seed` have been ported. All 8 numbered statements are open, including the large-prime-factor theorem.

The cubic is fixed and need not be monic. The threshold may depend on the polynomial. Keep the two root weights independent, the dyadic interval open on the left and closed on the right, and the strict upper endpoint for the exponent.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/recherche/cubics/Cubics.lean) are now compiled as an exposed module under Lean 4.37.1. All 25 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The port leaves the published claims unchanged. No revised manuscript is hosted here.
