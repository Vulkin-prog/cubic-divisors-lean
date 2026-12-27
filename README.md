# Two divisors of cubic polynomial values and the largest prime factor

[Zenodo v1](https://doi.org/10.5281/zenodo.25660510) · [Hexagon](https://hexagonmath.org/2612.08493v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/publications/sources/cubics-sources.zip)

PDF SHA-256 · `a50e39a693f1b8d36dd6d3447fc69bc9cf416e9b792e6dbcd9e3af5766cab817`

## Lean formalization in progress

The targets are the weighted two-divisor estimate for fixed irreducible cubic polynomials, its exponential-sum input, and the explicit lower density of integers producing a large prime factor.

Theorems 1.2 and 1.3, the four numbered results in §§3–7 and the box asymptotics for both regions of Lemma 2.1 are proved. Theorem 1.1 and the passage to general test functions in Lemma 2.1 remain open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies a bound for the divisor count in positive powers of the argument. Its proof is independent of the zero results in that repository.

The pinned dependency [PolynomialVisits](https://github.com/Vulkin-prog/polynomial-prime-visits-lean/tree/49465884d4260d85e59b2141fad6b8a79b706559) supplies the local polynomial root counts, including the uniform prime-power bound.
