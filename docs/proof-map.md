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
| 6 | Separating the parts of the phase | `lem:real` | Lemma 6.1 proved. Phase reduction in progress |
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

## Section 6. Separation on real intervals

[RealSeparation.lean](../CubicDivisors/RealSeparation.lean) · `Separation.lemma_6_1`
contains the two assertions of Lemma 6.1. `Separation.Cost` is an explicit
certificate built from products and absolutely convergent superpositions.
`Cost.test` applies a bound for separated weights to any finite paired sum.
`factorization` computes the integral exactly. `wave_cost` and `rapid`
include the extended sign ranges. The earlier algebraic reductions in §6
use different arguments and are tracked separately.

### §5, one representative for each scaled root

[Representative.lean](../CubicDivisors/Representative.lean) · `Lattice.representative`
takes a root of the monic cubic, already multiplied by the leading coefficient,
and `H³ < m ≤ 2H³`. In `Rep`, `u,v` are the **primitive** coordinates
and `l` is the content. The exact quotient `Rep.k` takes a scaled lift.
[UniformPole.lean](../CubicDivisors/UniformPole.lean) · `Rep.pole` and
`Rep.denom_unit` hold with a single `centre` determined by the primitive
pair and modulus. [RepresentativeBounds.lean](../CubicDivisors/RepresentativeBounds.lean)
bounds the content, primitive pair, both indices, Cramer numerator and
norm quotient. `Rep.recover` gives uniqueness of the modulus. The local
multiplicity of roots needed when grouping representatives is separate.

### §6, exact decomposition

[SupportPart.lean](../CubicDivisors/SupportPart.lean) · `Lattice.Split`
splits a positive integer uniquely according to a prescribed prime support.
[SmallPhase.lean](../CubicDivisors/SmallPhase.lean) · `short_long` proves
the combined small character identity, and `three_phases` includes the factor
modulo `p`. [PhaseProduct.lean](../CubicDivisors/PhaseProduct.lean) ·
`Frame.product` needs only row data and the two given reductions.
[FromRoot.lean](../CubicDivisors/FromRoot.lean) · `Rep.valid`, `Rep.row`
and `Rep.four_factors` produce the required data and phase from a chosen
representative of a scaled root. `Frame.periodic` proves periodicity
in `t`, `Frame.mask` enforces the condition on `m` and `Row.unit_star`
proves invertibility after lifting. No assertion about distribution in
the summation of §7 is used here.

### Local counts in §2 and the divisor parameters in §7

[OriginalCubic.lean](../CubicDivisors/OriginalCubic.lean) · `Summation.Cubic`
records the hypotheses on the original integer polynomial. `Cubic.choose_rep`
supplies a representative for every original root. [RootCRT.lean](../CubicDivisors/RootCRT.lean)
keeps the full residue at a product. `Local.powers` and `Local.bound`
in [LocalCounts.lean](../CubicDivisors/LocalCounts.lean) give both local
bounds of §2. `index_local` treats the index polynomial and `cubic_rad_count`
works with the monic norm polynomial. [OuterRadical.lean](../CubicDivisors/OuterRadical.lean)
proves the exact splitting criterion. `support_bound` and [sum_inv_rad](../CubicDivisors/OuterHarmonic.lean)
are uniform over all positive integers controlling the support.

### §7, area of a sublevel set

[IndexSlopes.lean](../CubicDivisors/IndexSlopes.lean) · `Summation.slopes`
gives the complex factorization. The argument through `width_cover` and
`width_int` in [VerticalSum.lean](../CubicDivisors/VerticalSum.lean)
also covers zero vertical coordinate. `primitive_class` reduces a primitive
pair to a root of the index polynomial for arbitrary divisors.
[AreaEstimate.lean](../CubicDivisors/AreaEstimate.lean) · `area` and
`area_ratio` give the bound in two normalizations.

### §7, stronger primitive-pair count

[ProjectiveGap.lean](../CubicDivisors/ProjectiveGap.lean) · `projective_gap`
proves separation using the nonzero determinant. `dyadic_count` and
`projective_raw` give the finite estimate. [ProjectiveArea.lean](../CubicDivisors/ProjectiveArea.lean)
· `Summation.projective_area` absorbs only dyadic endpoints and root classes
into the arbitrarily small power.

### §7, the weighted pair sum

[CombinedWeight.lean](../CubicDivisors/CombinedWeight.lean) · `charge`
bounds the losses on one dyadic block, including small index values.
[PairPrice.lean](../CubicDivisors/PairPrice.lean) defines `pricePair` and
`PairRange`. [WeightedArea.lean](../CubicDivisors/WeightedArea.lean) ·
`Summation.weighted_area` sums the entire range uniformly in the integer
controlling the prime support.

### §7, fixed parameters

[RowGrid.lean](../CubicDivisors/RowGrid.lean) and `Blocks.Grid` specify
the projections, congruence data and multiplicities. `grid_identity`,
`Grid.test` and `Grid.real_bound` apply the exchange estimate and then the
real separation, summing the repeated fibres. `Sizes.outside` handles the
complementary ranges. [UniformBill.lean](../CubicDivisors/UniformBill.lean)
· `Blocks.Grid.uniform` is the common estimate. Its input is a product
grid. Identifying the original sum with such grids is a separate step.

### §7, exact return to the original sum

[FullRoots.lean](../CubicDivisors/FullRoots.lean) · `Expansion.as_triples` is
the original sum. `forward`, `join` and `Link.unique` give the reindexing
in both directions. `Link.exact_value` recovers the phase and both
coefficients. `zero_value` handles pairs missing from the source.
[Rectangularization.lean](../CubicDivisors/Rectangularization.lean) ·
`partition_sum` and `to_grid` express the full sum as a sum over independent
products of two finite sets.

### §7. Complete summation

`FixedConstants`, `Admissible` and `OuterScales` give uniform estimates on the
frames that actually occur. `Multiplicity` bounds the coefficients and
`GroupBound` applies `Blocks.Grid.uniform`. `Expansion.control_exists` in
`Control` takes all loss
bounds at the same polynomial scale. `KeySum` counts both residue labels.
`LevelPrice` identifies the loss at a primitive direction. `RadicalSum`,
`LevelSum` and `AllFrames` sum the bills. `ExponentialPrice` makes the eight
powers of the loss explicit. `Exponential` proves `Expansion.theorem_1_3`
with `M = H^3` and the original `Blocks.errorSize`, directly as the three sums
over the two moduli and full roots.

### §8. One-sided Fourier bounds

`ChordBounds` through `GridSeries` compute the finite expansion up to
an additive constant. `WindowFactor` and `WindowBounds` sandwich the
centred fractional part. `SignedHarmonic` and `SmoothingPrice` contain the
real inequalities. `SampledModes` and `AveragePrice` pass to the rounded
arguments with complex weights. `EndpointPrice` proves
`Interval.discrepancy`, using tests for the weight, its conjugate and 1.

### §8. The interval theorem

`WindowChoice` chooses the grid. `TestAlgebra`, `TestEquality`, `TestOrder` and
`SampledWave` handle the two coordinates of arbitrary sampled pairs.
`RootTests.swap` interchanges the moduli with the full root unchanged.
`MovingRange` and `MovingArgument` give the chopped and separated endpoint
tests. `ClassInterval` counts actual integers with closed right endpoint.
`IntervalExpansion` and `PairedDiscrepancy` recover the weighted pairing.
`IndependentSuprema` and `MaximalDiscrepancy` pass to the individual suprema,
and `below_maximal` verifies the reverse comparison with any selection.
`SourceCount`, `ExponentialTests` and `LogarithmicPrice` supply the uniform
constants. In `MaximalIntervals`, `Interval.maximal_strong` is the
general form and `Interval.theorem_1_2` uses exactly the article's families
of intervals in both orientations.

### §2. The prime measure

`IdealLog`, `IdealOrders` and `BallRemainder` use the actual multiplicity of
each prime ideal. `PrimeErrors`, `InertiaRemainder` and `IdealAsymptotic`
estimate the remainders. `LogLaw` yields the degree-one logarithmic law.
`RootLog` transfers it, with the provenance recorded in NOTICE.
`PrimeAverage.irreducible_log` and `PrimeAverage.LogLaw.uniform` give the
closed-interval cumulative estimate with the floor at each endpoint.

### §2. Distinct tuples

`PrimeMasses` and `BandLimit` pass to fixed intervals. `DistinctSelections`
uses functions with value 1 in inactive coordinates. `SelectionBounds`
bounds the number of representations of one product, and
`SelectionDensities` proves the CRT identity. `CoincidenceLoss` and
`MainDensity` prove `Mass.product_law` for the main term.

### §2. Both box estimates

`ClassHits` and `BoxErrors` separate the discrepancy over full roots.
`SelectionCharge` and `BoxLimit` handle the range below total mass one.
`ColumnWindows`, `ColumnDeletion` and `ErrorRectangle` use row-dependent
singletons. `RectangleRates` and `RectangleSaving` implement the exponent
calculation. `BinaryScales` through `BinarySummation` sum the dyads.
`Mass.domain_box` in `BoxDomain` covers both open regions.

### §2. Test functions

`UnitMesh` through `TileMeasures` prove the grid and convergence
lemmas for a finite real product. `ListTests` and `UniformSelections`
give the arithmetic limit for a fixed mesh. `LowerTests`,
`CompactTests` and `ListLimits` prove `Mass.lemma_2_1_simplex`,
`Mass.lemma_2_1_triangle` and `Mass.lemma_2_1_open`, with stronger
union statements in `Mass.compact_tests` and `Mass.lower_limit`.

### §2. The mean with multiplicities

`PrimePortions` and `LargestFactor` prove the pointwise identities,
the cutoff at two large factors and the upper bound on the deficit.
`CubicGrowth` gives `Mass.scaling` for the actual polynomial.
`PrimeLevels`, `PowerCost` and `SupplyMean` prove the estimates
`Mass.mean_cost` and `Mass.supply_limit` for the full multiplicity sum.

### §2. Reduction of Theorem 1.1

`AverageTools`, `DensityEvent` and `DensityReduction` prove
`Mass.density_reduction`. `FactorialSums` gives `Mass.nu_draw`,
the identity of the sum over ordered divisors with its average
over integers. `FreshSelection` splits off a fresh prime.
`SelectionBalance` gives `Mass.gain_mean` for arbitrary test
functions and tuple lengths.

### §2. Pointwise estimate

`Allocation` partitions the ranges charged to T. `BalanceCost`
proves an upper charge for each signed balance. `RowTests` defines
the three tests with their rational linear coefficients.
`SingleCharge`, `PairCharges` and `AllocationSum` use the original
AM–GM and coverage results from `Seed` to obtain
`Charge.net_charge` and `Charge.surplus_bound`.

### §2. The mean surplus

`TestSupport` and `TestEstimates` check the hypotheses of the
list limits. `MarginalIntegral` and `TestGain` prove exact cancellation.
`TestBoundaries` and `TestShapes` verify the three actual tests.
`SurplusMean` gives `Charge.surplus_mean` with three integral terms,
and `Charge.density_from_table`.

### §2. Numerical comparison and the main theorem

`SliceFormulas` and `TableSlices` perform the real change of coordinates.
`CubicQuadrature` proves the exact polynomial rule.
`TriangleQuadrature` verifies each rational integral.
`LargestPrime` proves `Charge.theorem_1_1`, `Charge.density_example`,
`Charge.exact_density`, `Charge.improved_density`,
`Charge.improved_strict` and `Charge.improved_example`.
The count in `Mass.relative` uses `X < n ≤ 2X` and divides by X.
`Mass.greatest` is the largest prime divisor, with value 1 for 1.

### §1. Unnumbered consequences

`DivisorWeights` proves the rescaling for independent complex
coefficients. `DivisorMaximal` gives `Interval.weighted_maximal`
and `CompactSaving` gives `Interval.compact_saving` for the two
orientations simultaneously.

All eight numbered results have Lean proofs, as do the divisor-weighted and compact-region consequences of Theorem 1.2. The Palomar comparison is in preparation.
