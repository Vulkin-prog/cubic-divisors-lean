# Two divisors of cubic polynomial values and the largest prime factor

[Zenodo v1](https://doi.org/10.5281/zenodo.25660510) · [Hexagon](https://hexagonmath.org/2612.08493v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/publications/sources/cubics-sources.zip)

PDF SHA-256 · `a50e39a693f1b8d36dd6d3447fc69bc9cf416e9b792e6dbcd9e3af5766cab817`

## Lean 4.37.1 formalization

Fix a polynomial of degree three with integer coefficients, irreducible
over the rationals. For how many integers `X < n ≤ 2X` does `|F(n)|`
have a prime factor exceeding `n^(1+c)`? We divide the count by `X`
and take the lower limit as `X` tends to infinity.

| Bound | Exponent range for a positive bound | Lower limit at `c = 1/5000` |
| --- | --- | --- |
| Theorem 1.1 in the first edition | `0 ≤ c < 149/744000` | `≥ 1/1859256` |
| Simpler strengthened estimate | `0 ≤ c < 1/4976` | `> 1/518126` |
| Exact integral | `0 ≤ 2c < δ` | `> 1/503689` |

Here `δ = 243952149508382720 / 606869450187875558451`. The full
lower bound is `(δ − 2c) / (1 − 2c)` for `0 ≤ 2c < 1`. The constant
is independent of the polynomial. The threshold in `X` can depend on it.
The proof counts distinct primes in pairs and triples and keeps
multiplicities in the mean of the small prime part.

[All 36 comparison statements](docs/statements.md) · [Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

The library proves all eight numbered results in the first edition.
It includes the two maximal estimates with independent complex weights
and a uniform power saving for compact subsets of the extra triangle.
The roots in the exponential sum run through all solutions modulo
the product, including when its two factors have a common divisor.

## Verification

The [comparison file](CubicChallenge.lean) imports only Mathlib.
Its 36 placeholders mark the statements for the comparator.
The [solution](CubicSolution.lean) imports the [proof library](CubicDivisors.lean)
and supplies the proofs independently of the comparison file.
The [configuration](comparator.json) permits only `propext`,
`Classical.choice` and `Quot.sound`.

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
bash scripts/check.sh
```

The script compares the statements and definitions in Lean's public and full environments, checks the list of targets and audits the transitive proof dependencies.

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies a bound for the divisor count in positive powers of the argument. Its proof is independent of the zero results in that repository.

The pinned dependency [PolynomialVisits](https://github.com/Vulkin-prog/polynomial-prime-visits-lean/tree/49465884d4260d85e59b2141fad6b8a79b706559) supplies the local polynomial root counts, including the uniform prime-power bound.
