# Independent comparison of the statements

[Article and library map](proof-map.md) · [Proof changes](changes.md) · [Configuration](../comparator.json)

Each comparison name starts with `CubicValues`. Its library counterpart
starts with `Cubics`. Only `Mass.logarithmic` has a different suffix. It uses
`PrimeAverage.irreducible_log` with its uniform estimate. The first column leads to
the standalone statement, the third to the application of the proof and
the fourth to the theorem in the library. Every numbered result in the
first edition has its own comparison target.

| Statement | Result | Derivation | Library |
| --- | --- | --- | --- |
| [CubicValues.Charge.theorem_1_1](../CubicChallenge.lean#L102) | Published lower density on its full exponent range. | [proof](../CubicSolution.lean#L51) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L52) |
| [CubicValues.Charge.density_example](../CubicChallenge.lean#L105) | Published numerical consequence for c equal to 1/5000. | [proof](../CubicSolution.lean#L55) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L57) |
| [CubicValues.Charge.exact_density](../CubicChallenge.lean#L110) | Bound with the exact coefficient, positive when twice c lies below it. | [proof](../CubicSolution.lean#L61) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L39) |
| [CubicValues.Charge.improved_density](../CubicChallenge.lean#L113) | Simpler stronger lower bound up to the open endpoint 1/4976. | [proof](../CubicSolution.lean#L65) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L44) |
| [CubicValues.Charge.improved_strict](../CubicChallenge.lean#L116) | Numerical consequence of the simpler bound. | [proof](../CubicSolution.lean#L69) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L67) |
| [CubicValues.Charge.improved_example](../CubicChallenge.lean#L119) | Numerical consequence of retaining the exact integral. | [proof](../CubicSolution.lean#L73) | [LargestPrime](../CubicDivisors/LargestPrime.lean#L62) |
| [CubicValues.Expansion.theorem_1_3](../CubicChallenge.lean#L155) | Weighted exponential sum, counting every full root even at shared factors. | [proof](../CubicSolution.lean#L110) | [Exponential](../CubicDivisors/Exponential.lean#L39) |
| [CubicValues.triangular_band](../CubicChallenge.lean#L168) | Equivalence of the two descriptions of the open triangle. | [proof](../CubicSolution.lean#L124) | [Seed](../CubicDivisors/Seed.lean#L296) |
| [CubicValues.Interval.theorem_1_2](../CubicChallenge.lean#L193) | Both maximal bounds. P may start at one and X at zero. | [proof](../CubicSolution.lean#L150) | [MaximalIntervals](../CubicDivisors/MaximalIntervals.lean#L79) |
| [CubicValues.Interval.maximal_strong](../CubicChallenge.lean#L200) | Arbitrary families of interval pairs with the indicated endpoint bounds. | [proof](../CubicSolution.lean#L158) | [MaximalIntervals](../CubicDivisors/MaximalIntervals.lean#L58) |
| [CubicValues.Interval.weighted_maximal](../CubicChallenge.lean#L216) | Divisor weights on both moduli and both orientations. | [proof](../CubicSolution.lean#L175) | [DivisorMaximal](../CubicDivisors/DivisorMaximal.lean#L37) |
| [CubicValues.Interval.compact_saving](../CubicChallenge.lean#L223) | Uniform power saving over compact subsets of the extra triangle. | [proof](../CubicSolution.lean#L183) | [CompactSaving](../CubicDivisors/CompactSaving.lean#L70) |
| [CubicValues.Summation.Local.powers](../CubicChallenge.lean#L237) | A single bound on the number of roots for all positive prime powers. | [proof](../CubicSolution.lean#L198) | [LocalCounts](../CubicDivisors/LocalCounts.lean#L55) |
| [CubicValues.Summation.Local.bound](../CubicChallenge.lean#L240) | Subpower growth on arbitrary positive moduli. | [proof](../CubicSolution.lean#L202) | [LocalCounts](../CubicDivisors/LocalCounts.lean#L60) |
| [CubicValues.Mass.logarithmic](../CubicChallenge.lean#L246) | Uniform cumulative convergence of the normalized, weighted prime measures. | [proof](../CubicSolution.lean#L209) | [RootLog](../CubicDivisors/RootLog.lean#L113) |
| [CubicValues.Mass.scaling](../CubicChallenge.lean#L265) | Existence of a fixed admissible scale. | [proof](../CubicSolution.lean#L236) | [CubicGrowth](../CubicDivisors/CubicGrowth.lean#L64) |
| [CubicValues.Mass.supply_limit](../CubicChallenge.lean#L267) | The mean mass with multiplicities tends to one. | [proof](../CubicSolution.lean#L239) | [SupplyMean](../CubicDivisors/SupplyMean.lean#L75) |
| [CubicValues.Mass.nu_draw](../CubicChallenge.lean#L310) | Equality with the uniform average of the pointwise sums. | [proof](../CubicSolution.lean#L283) | [FactorialSums](../CubicDivisors/FactorialSums.lean#L74) |
| [CubicValues.Mass.lemma_2_1_simplex](../CubicChallenge.lean#L320) | Simplex with a fixed margin. Boundedness and a.e. continuity express the Lebesgue criterion. | [proof](../CubicSolution.lean#L294) | [CompactTests](../CubicDivisors/CompactTests.lean#L64) |
| [CubicValues.Mass.lemma_2_1_triangle](../CubicChallenge.lean#L325) | Continuous tests supported on a compact subset of the extra triangle. | [proof](../CubicSolution.lean#L300) | [ListLimits](../CubicDivisors/ListLimits.lean#L35) |
| [CubicValues.Mass.lemma_2_1_open](../CubicChallenge.lean#L330) | Lower limit on an open subset for nonnegative tests. | [proof](../CubicSolution.lean#L306) | [ListLimits](../CubicDivisors/ListLimits.lean#L58) |
| [CubicValues.Mass.compact_tests](../CubicChallenge.lean#L337) | Signed Riemann integrable tests supported on a compact subset of the union. | [proof](../CubicSolution.lean#L314) | [CompactTests](../CubicDivisors/CompactTests.lean#L46) |
| [CubicValues.Mass.lower_limit](../CubicChallenge.lean#L342) | Nonnegative tests continuous where positive, with an extended-real lower limit. | [proof](../CubicSolution.lean#L320) | [ListLimits](../CubicDivisors/ListLimits.lean#L48) |
| [CubicValues.lemma_3_1](../CubicChallenge.lean#L367) | The progression bound under the published size and step restrictions. | [proof](../CubicSolution.lean#L346) | [EnergyBound](../CubicDivisors/EnergyBound.lean#L100) |
| [CubicValues.energy_strong](../CubicChallenge.lean#L373) | One gcd in the second term for arbitrary steps and all lengths through q. | [proof](../CubicSolution.lean#L353) | [EnergyBound](../CubicDivisors/EnergyBound.lean#L89) |
| [CubicValues.energy_all](../CubicChallenge.lean#L378) | Arbitrary positive lengths with an extra main term for long progressions. | [proof](../CubicSolution.lean#L359) | [EnergyBound](../CubicDivisors/EnergyBound.lean#L78) |
| [CubicValues.bilinear_eighth](../CubicChallenge.lean#L395) | Finite orthogonality bound in terms of additive energy. | [proof](../CubicSolution.lean#L377) | [BilinearEnergy](../CubicDivisors/BilinearEnergy.lean#L55) |
| [CubicValues.corollary_3_2](../CubicChallenge.lean#L404) | Published bilinear bound. | [proof](../CubicSolution.lean#L387) | [ReciprocalBilinear](../CubicDivisors/ReciprocalBilinear.lean#L54) |
| [CubicValues.bilinear_strong](../CubicChallenge.lean#L412) | Stronger dependence on the gcd for all lengths through q. | [proof](../CubicSolution.lean#L396) | [ReciprocalBilinear](../CubicDivisors/ReciprocalBilinear.lean#L34) |
| [CubicValues.Exchange.lemma_4_1](../CubicChallenge.lean#L441) | The published exchange estimate, including translations and the class modulus V. | [proof](../CubicSolution.lean#L426) | [ExchangeBound](../CubicDivisors/ExchangeBound.lean#L48) |
| [CubicValues.Exchange.exchange_strong](../CubicChallenge.lean#L452) | Only the bounds P at most q and q at most the fourth power of H are needed on q. | [proof](../CubicSolution.lean#L438) | [ExchangeBound](../CubicDivisors/ExchangeBound.lean#L27) |
| [CubicValues.Separation.lemma_6_1](../CubicChallenge.lean#L469) | Both separation costs for the phase and the Fourier transform. | [proof](../CubicSolution.lean#L456) | [RealSeparation](../CubicDivisors/RealSeparation.lean#L38) |
| [CubicValues.Separation.Cost.test](../CubicChallenge.lean#L480) | Application of separation cost to finite bilinear tests. | [proof](../CubicSolution.lean#L468) | [SeparationTest](../CubicDivisors/SeparationTest.lean#L55) |
| [CubicValues.Separation.wave_cost](../CubicChallenge.lean#L487) | Uniform cost with independent real maps of sizes at most R and one. | [proof](../CubicSolution.lean#L476) | [GaussianPrice](../CubicDivisors/GaussianPrice.lean#L84) |
| [CubicValues.Separation.rapid](../CubicChallenge.lean#L493) | Arbitrary signs of both factors in the rapid-decay estimate. | [proof](../CubicSolution.lean#L483) | [FourierDecay](../CubicDivisors/FourierDecay.lean#L73) |
| [CubicValues.Summation.projective_area](../CubicChallenge.lean#L518) | Uniform count for the primitive pairs with bounded second coordinate. | [proof](../CubicSolution.lean#L509) | [ProjectiveArea](../CubicDivisors/ProjectiveArea.lean#L43) |
