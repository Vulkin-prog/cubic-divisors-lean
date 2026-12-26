# Proof map for cubics

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25660510).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | Two divisors beyond the length of the interval | `th:large`, `th:count`, `th:exp` | Open |
| 2 | The mass supplied by two and three primes | `lem:lists` | Open |
| 3 | Two reciprocals on a progression | `lem:energy`, `cor:bil` | Both proved |
| 4 | Replacing a modulus by a difference | `lem:exchange` | Proved |
| 5 | A short representative of each cubic root | Supporting argument | Open |
| 6 | Separating the parts of the phase | `lem:real` | Open |
| 7 | Summing over the cubic representatives | Supporting argument | Open |
| 8 | Returning to the interval of integers | Supporting argument | Open |

## Preliminary verifications

[Seed.lean](../CubicDivisors/Seed.lean) keeps the original namespace `Cubics`.

* §§5–6 · `index_columns` through `shared_pole` verify identities for representatives and individual divisibilities. Existence and uniform counting of the representatives still require proof.
* §§1–2 · `amgm3` through `numerical_density` verify the finite covering bound, numerical inequalities and the conversion from an assumed mass inequality. The required limiting mass is open.
* §§3–4 and 7–8 · `annihilator` through `triangular_band` check finite level equations, the algebra of exchange and inequalities between parameters. The energy estimate is supplied below. The bilinear bound is also proved below. The sum over cubic roots remains open.

## Full proofs in Section 3

[EnergyBound.lean](../CubicDivisors/EnergyBound.lean) · `lemma_3_1` recovers the published inequality, `energy_strong` and `energy_all` give the extensions. `progressionEnergy` is the cardinality of an explicit filter of ordered quadruples on the retained indices. `energy_levels` proves the second-moment identity. The proof uses `short_exists`, `Short.nonlinear_count`, `exceptional_count`, `short_energy` and `long_energy`. See the [derivation](changes.md) for the two choices of scale.

[ReciprocalBilinear.lean](../CubicDivisors/ReciprocalBilinear.lean) · `corollary_3_2` recovers the published bound and `bilinear_strong` gives the stronger version. `reciprocal_eq` identifies the actual reciprocal phase, `fourth_moment` uses exact orthogonality and `bilinear_eighth` handles arbitrary finite index sets.

## Full proof in Section 4

[ExchangeKernel.lean](../CubicDivisors/ExchangeKernel.lean) · `exchange_kernel` bounds the separated reciprocal kernel for a nonunit frequency. [OrderMask.lean](../CubicDivisors/OrderMask.lean) · `Rect.band_bound` imposes a dyadic window on the difference and a congruence class.

[ExchangeBound.lean](../CubicDivisors/ExchangeBound.lean) · `Exchange.lemma_4_1` is the full statement and `Exchange.exchange_strong` extends the range. `Exchange.translation` converts the sum over all integers on a common real interval. `Exchange.twisted_cs` keeps all labels together for the diagonal, using `Exchange.potential_sub` even on the added rows. `Exchange.positive_eq` and `Exchange.shifted_bound` reindex and estimate the off-diagonal terms. `Exchange.finite` separates finite losses from the use of the divisor and logarithmic bounds.

Sections 3 and 4 are proved, including extensions of all three estimates. Five of the eight numbered statements remain open, including the large-prime-factor theorem.
