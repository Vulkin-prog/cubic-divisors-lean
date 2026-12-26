# Proof map for cubics

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25660510).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | Two divisors beyond the length of the interval | `th:large`, `th:count`, `th:exp` | Open |
| 2 | The mass supplied by two and three primes | `lem:lists` | Open |
| 3 | Two reciprocals on a progression | `lem:energy`, `cor:bil` | Open |
| 4 | Replacing a modulus by a difference | `lem:exchange` | Open |
| 5 | A short representative of each cubic root | Supporting argument | Open |
| 6 | Separating the parts of the phase | `lem:real` | Open |
| 7 | Summing over the cubic representatives | Supporting argument | Open |
| 8 | Returning to the interval of integers | Supporting argument | Open |

## Preliminary verifications

[Seed.lean](../CubicDivisors/Seed.lean) keeps the original namespace `Cubics`.

* §§5–6 · `index_columns` through `shared_pole` verify identities for representatives and individual divisibilities. Existence and uniform counting of the representatives still require proof.
* §§1–2 · `amgm3` through `numerical_density` verify the finite covering bound, numerical inequalities and the conversion from an assumed mass inequality. The required limiting mass is open.
* §§3–4 and 7–8 · `annihilator` through `triangular_band` check finite level equations, the algebra of exchange and inequalities between parameters. The energy and exponential-sum estimates remain open.

The 25 preliminary checks in `CubicDivisors.Seed` have been ported. All 8 numbered statements are open, including the large-prime-factor theorem.
