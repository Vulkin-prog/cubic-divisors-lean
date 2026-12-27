# Mathematical and implementation changes

## Scope

All eight numbered results have Lean proofs, as do the divisor-weighted
and compact-region consequences of Theorem 1.2. The [comparison table](statements.md)
distinguishes the published statements from their extensions. The cubic
is fixed and need not be monic. The threshold may depend on the polynomial.
The proofs keep the root weights independent, use the dyadic interval open
on the left and closed on the right, and retain the strict upper endpoint
for a positive lower bound.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/recherche/cubics/Cubics.lean) are now compiled as an exposed module under Lean 4.37.1. All 25 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The library recovers the first edition and proves the extensions below. No revised manuscript is hosted here.

## Section 3 · the energy of the two reciprocals

Write `g = gcd(q, |j|)` and `W = sqrt(q/N)`. For positive `N ≤ q`, `energy_strong` bounds the ordered quadruple count by a constant depending on ε times

    q^ε (N² + g N^(7/2) / sqrt(q)).

The first term has no gcd loss. The second loses a single power of `g`. Lemma 3.1 in the paper allows `g⁴` on both terms and requires `100 N ≤ q / gcd(q, j²)`. For arbitrary positive lengths, `energy_all` adds the term `g N⁴ / q` outside the first bound. These statements also allow zero step. They do not address an optimal gcd exponent.

* A collision between two boxes only needs a multiplier difference `b` with `bj ≠ 0` modulo `q`. A unit denominator then forces each integer factor to be nonzero. We use the full period `q/g`. If `W ≥ 2g` the two box counts are the ceilings of `NW/(2g)` and `W/2`. Their product is strictly less than the period. Distinct indices suffice even when coefficient pairs coincide.
* This gives `|A| NW ≤ 2qg` and `|C| W ≤ 2q`. For `A ≠ 0` there are at most `1 + 12gN/W` integer constants. A solution at fixed constant is determined by the sign and absolute value of a divisor of a nonzero integer of size at most `4q²`.
* For `A = 0` take `r = q / gcd(q, |jC|)`. Then `W ≤ 2rg` and `f_x + f_y = 0` modulo `r`. Two such pairs with the same `x` satisfy `2 f_x (y−z) = 0` modulo `r`. Cancelling the unit `f_x` gives spacing at least `r/2`, also for even `r`. Counting over eligible divisors costs one divisor bound.
* If `W < 2g`, periodicity gives `N³(1 + gN/q)` directly.

The divisor estimate comes from `PrimeVariance.Divisors`. The remaining arguments above are included here. The original range and both original gcd factors are recovered explicitly by `lemma_3_1`.

## Section 3 · the bilinear sum

For arbitrary positive `N ≤ q`, `bilinear_strong` bounds the absolute value of the sum in Corollary 3.2 by a constant depending on ε times

    q^ε N² (q/N⁴ + g²/N)^(1/8).

Thus the step has no cost on the first term inside the parenthesis and costs at most `g^(1/4)` on the whole bound. The original `g` factor is recovered explicitly. The weights may be arbitrary complex numbers of modulus at most one on the retained indices. The numerator is a unit. The inversion in `reciprocalSum` is the inverse of the product modulo `q`.

The alignment factor `conj(z)/z` is zero at `z = 0` under the division convention in Lean. Modulus at most one suffices throughout, including for the weighted fourth moment. There is no assumption that an inner sum is nonzero.

## Section 4 · the separated sum

Multiplication by `j` modulo `q` has fibres of size at most `g = gcd(q, |j|)`. Accordingly, the weighted fourth moment for numerator `a j` with `a` a unit is at most `g q E`. Combining with `energy_all` directly at modulus `q` gives `exchange_kernel` for every `0 < P ≤ min(N, q, H)`. Its bound is a constant depending on ε times

    q^ε g N² ((H³ + q) / P⁴)^(1/8).

This removes the intermediate change of modulus and the shortness check in the separated estimate. Both `a` and the undilated step must be units. The new statement concerns a single progression.

The interval on differences can be separated by binary comparison. An equality of two finite labels costs one by character orthogonality. Comparing two integers below `2^k` reduces to comparing their integer halves, plus the case of equal halves and opposite final bits in the prescribed order. This costs at most `k`. The two endpoints and the additional congruence therefore cost at most `2(1 + floor(log₂(4M)))` for indices in `[1,M]` and `P ≤ M`.

## Section 4 · the full exchange estimate

`Cubics.Exchange.lemma_4_1` proves the published bound and `exchange_strong` weakens the lower scale conditions to `1 ≤ P ≤ H` and `P ≤ q`. The upper bound `q ≤ H⁴` and `1 ≤ H₁ ≤ H` remain in place. The outer modulus runs over all integers in the dyadic range coprime to `q`. The interval common to the weights can be translated by any real amount. The constant depends only on ε and the common interval length constant. This extension is local to the lemma. The numerical improvement to Theorem 1.1 comes from the weights and the cutoff in Section 2.

Here is why the coprimality test on the outer modulus can be omitted from the off-diagonal analysis. Write `f_x = B + l x` and `δ(x,y) = (x−y)/p` for indices in the same class modulo `p`. For each such class of retained indices choose one element `t`, if there is one. When `p` is a nonunit modulo `q`, assign the artificial phase with argument

    −a l δ(x,t) / (f_x f_t).

The outer weight on those rows is zero. This preserves the initial sum before Cauchy–Schwarz. On a triple in one class, expand the numerators to obtain

    δ(x,t) f_y − δ(y,t) f_x = δ(x,y) f_t.

The difference of the assigned arguments therefore equals `−a l δ(x,y) / (f_x f_y)`, just as on the unit rows. After Cauchy–Schwarz every row can be counted with this same identity. The diagonal is counted before separating the label modulo `V`. This also eliminates the inclusion-exclusion cost on `p`.

Only positive differences are reindexed, with the opposite order handled by complex conjugation. For a fixed positive shift `i` the common progression has at most `1 + floor((M−1)/i)` places when the integer interval has `M` places. The endpoint test is retained. The final summation uses the divisor bound for the harmonic sum of gcds.

## Section 6. A single Gaussian integral in place of Fourier series

The separation cost of the real phase remains O(√R) for |x| ≤ R and
**all** |y| ≤ 1, including zero and negative y. Put z = 1 + iR. Then

    e(xy) = (π/z)^(-1/2) exp(π²x²/z) ∫ e(xu) exp(−z(u−y)²) du.

The integral is absolutely convergent. The factor depending on x is
bounded by √(2R/π) exp(π²), because the real part of 1/z is 1/(1+R²).
The other factor has absolute value at most exp(1−u²/2). This proves the
required estimate without a partition by size, a cutoff, or a Fourier
series. The displayed constant was chosen for convenience.

Integrate this certificate on the compact support of Φ to get a first
bound for its Fourier transform at σxy. At high frequency differentiate Φ
and divide the resulting transform by 2πiσxy. The reciprocal is itself a
product of two functions of separate variables. Each iteration therefore
gains one power of (1+|σ|) once both |x| and |y| lie in [1/2,1].
This proves the second assertion on both signs of each interval. The
constant is independent of the two sampling sets. No change of the final
largest-prime-factor exponent follows from this lemma alone.

## An integral route to the pole in §5

Let `G(U,V)` be the homogenization of the monic cubic, with coefficients
`B,C,D`. The proofs use `Q=G(u−Bv,v)` and two polynomial identities

* `(u−Bv)J(t)−vZ(t)=Q`,
* `G(Z(t),J(t))=Q A(t)`.

Consequently `Q` and `A(t)` cannot vanish for a nonzero pair if the cubic
has no rational root. This avoids building an order and invoking the
absence of intermediate fields. Evaluating at the residue gives the norm
and Cramer divisibilities directly. The argument works with every integer
lift and includes negative coefficients. `content_square` and `integer_k`
perform the divisions over the integers. No inverse of `m` or of the content
modulo the core of the index is used. The unit assertion holds even if
the core shares primes with both. Explicit majorants are in `Sizes` and
`RepresentativeBounds`. The lattice construction works for `H ≥ 2`.

This proves the input used from §5. It does not purport to formalize the
auxiliary field-theoretic interpretation of each determinant or the
Vandermonde derivation of the three slopes.

## One small character suffices in §6

After absorbing the sign of `aQe/ℓ` into the frequency, write `V = w v` with
`w` supported on `q` and `v` coprime to it. Put `D = t − ℓs₀` and `K` equal
to the signed frequency times `k₀`, so that `D K ≡ A mod q`. Take a fixed
inverse `I(D)` modulo `q w` and put `L = A I(v)` using the same modulus.
The remainder

`S = (K − v L I(D))/q`

is an integer by the congruence modulo `q`. Thus the factor of modulus
`q V` after splitting off `p` equals

`e_V(S/p) e_{q w}(L/(pD))`.

In particular the two small factors in the article can be combined
without choosing a lift parameter `z_t` or splitting `q` from `w`.
The two inverses are taken in the displayed moduli. Neither this step
nor the unit argument excludes shared factors of `q` and `V`. The remaining
character at `p` has its exact mask for coprimality with `m`. All signs
and the modulus-one case are included.

## Local counts and a finite substitute for the Euler product of §7

The integer polynomial may have either leading sign. Irreducibility is
required only after mapping to the rationals. Scaling by the actual
leading coefficient gives the monic model directly. For local counts
we use `PolynomialVisits.uniform_prime_power` at the pinned revision
and prove the exact formula at a general modulus by Chinese remaindering.
There is a separate bound uniform over all monic cubics on squarefree moduli.

For `d > 0` let `r(d,b)` be the product of the distinct primes of `b` not
dividing `d`. For each `ε > 0` and `L ≥ 1` we prove

`∑_{b ≤ L} 1/r(d,b) ≪_ε (L²d)^ε (1 + log L)`,

where the sum starts at one, and arbitrary subsets work as well. For
fixed `l = r(d,b)` every prime divisor of `b` divides `d l`. A finite
geometric estimate on the prime exponents bounds the size of that
fibre by `O_ε((L d l)^ε)`. Sum `1/l` harmonically. This suffices even
after dropping the factor `b^(−3/16)` in the second divisor sum of §7
in the polynomially bounded range. There is no need to prove convergence
of a second Euler product.

## Geometry of the index form in §7

The primitive index polynomial is a translate of the original monic
cubic. Its separability gives three distinct slopes in the complex
numbers. If `|Q(u,v)| ≤ T³` then one real part `r` of these slopes has

`|u − r v| ≪ T³/(T+|v|)²`.

To see this, choose a nearest factor. Its distance is at most `T` and
both other distances are at least a constant times `|v|` by the triangle
inequality. The displayed majorant sums to at most a constant times
`T²+T` by telescoping. This gives the area bound for all `U ≥ 1` and
`R > 0` without any horizontal bound on `u`, with explicit loss `d^ε`
for the prescribed divisor `d`.

## Improving the rounding term in the area estimate

For `2U ≥ 1`, `T > 0` and an arbitrary prescribed divisor `d ≥ 1`,
the count of primitive pairs with `|v| ≤ 2U`, `d ∣ Q(u,v)` and
`|Q(u,v)| ≤ T³` is at most

`C(F,ε) (4Ud)^ε (1 + T²/d)`.

The vertical estimate above had a cost proportional to `U` in place of
one. To obtain the new bound, fix the sign of a nonzero `v`, a dyadic
range `J ≤ |v| < 2J`, a slope and a root class modulo `d`. Two different
primitive pairs have distinct quotients `u/v`, with a nonzero determinant
divisible by `d`. Thus the quotients are spaced by at least `d/(4J²)`.
The width estimate confines them to an interval of length `O_F(T²/J²)`.
Each range therefore contributes `O_F(1+T²/d)` per slope and root class.
Dyadic lower endpoints are supported on the prime 2. When `v=0` the
only possibilities are `u=±1`. No lower bound on `T` is needed.

## An integrable combined weight

Write `n=|Q(u,v)|` for the primitive index and `d=[n]_m` for any
prescribed support integer `m ≥ 1`. On any set of primitive pairs with
`|v| ≤ 2U` and `1 ≤ n ≤ min(Y,A U³)` we obtain

`∑ √(d U³/n) ≪_{F,ε} Y^ε A U²`,

uniformly for `A ≥ 1`, `1/2 ≤ U ≤ Y`, `Y ≥ 2` and `m ≤ Y`.
The two losses are paid simultaneously, without restrictions on `d`
or a lower cutoff on `n`. For each dyadic block `J ≤ n < 2J` take
`T³=2J` in the improved area estimate. Since `d ≤ 2J` the rounding
term times the weight is at most `2U²`. For the volume term use `d ≥ 1`
and `J ≤ A U³`. Dyadic endpoints and possible values of `d` both have
prescribed prime support. The estimate concerns the primitive-pair
sum and makes no assumption on the later cancellation in each group.

## One cost for every group in §7

At fixed parameters, sum the row weights with a common progression index
and the column weights with a common modulus. The exchange identity then
includes the multiplicities directly, with no ordering of the lists and
no padding at missing positions. This works also after arbitrary bounded
perturbations of the rows and columns, which gives the input for the
Gaussian separation.

Put `L=ℓ√(Q₀ H³/|Q|)`. Its exact identity `L² ℓ q=H³` makes it possible
to use a single bound proportional to `P H 𝓑 L/l`. Within the range
of the exchange estimate the lift costs at most the allowed factor of
`b`. Outside it the elementary count suffices. For example, `q_*<P/b`
implies `L²≥H/2` since `ℓ≤2H`. A modulus `q_*>H⁴` forces `b≫_F H`,
and if `P/b<1` or `H/l<1` then `b>P`. The inequalities `√H 𝓑≥1` and
`P 𝓑≥1` pay for these ranges. This group estimate assumes only
`1≤P≤H`, the displayed size bounds and bounded projection multiplicities.
It uses none of the four cuts of the article.

## Exact reindexing at a composite product

The partition starts with triples `(m,d,z)` for full roots `z` modulo
`md`. The initial representative is a function only of `m` and `z mod m`.
For each fixed frame, progression class and root modulo `b`, use the row
and column projections of the actual set. A compatible pair in the two
projections gives a unique triple by Chinese remaindering modulo `mb` and
`p`. The prescribed splitting of `d` is recovered from the condition on
the outside radical and the coprimality mask. The two coefficients still
see the correct roots. All other pairs contribute zero. This argument
never infers uniqueness of a root modulo `mb` from reductions modulo
`m` and `b`.

### Theorem 1.3 without the exceptional cuts

For an integral cubic irreducible over the rationals, `Expansion.theorem_1_3`
proves the article's full estimate for all real `H ≥ 2`, `1 ≤ P ≤ H` and all
nonzero integer frequencies up to `H³P` in absolute value. The weights may
be arbitrary off their respective root sets. The extension below `H^(3/4)`
does not give a new cancellation range.

All four exclusions at the start of the sum in §7 can be avoided. We use
the same bill for each frame even when its short sum is outside the range
of the exchange estimate. The two labels over a frame cost at most `E²`,
using the monic norm polynomial only at a squarefree modulus. The sum over
`b` costs `E` by the coprime radical bound. The sum over primitive directions
at each scale costs `E` by the projective area argument, including all
small and large values of the binary cubic. The remaining scale sum costs
`E` by the harmonic bound. The two signed integer coordinates `g,e` range over
bounded sets. Together with a coefficient bounded by a constant times `E³`
this costs `E⁸`, with `E ≤ C(A⁴H⁷)^(ε/56)` for constants depending only on the
polynomial and ε. In particular there is no exceptional contribution to
estimate after summing the bills.

### A finite alternative for §8

`Interval.discrepancy` bounds differences of fractional parts for arbitrary
samples and weights, given exponential tests. Take `N = 2r+1` and replace
each argument x by `floor(Nx)/N`. The single jump of the fractional part
determines all its nonzero Fourier coefficients on this grid. The constant
term cancels between endpoints. Averages over shifts 1 through j and 1−j
through 0 give one-sided inequalities with error j/N, including at the
jump itself. Their multipliers have size at most min(1,2N/(j|h|)).
This decay pays both for moving the phase back from the grid and for
the square-root cost of separating the endpoint. The only required
frequencies have `1 ≤ |h| ≤ r`. This argument uses neither smooth bump
functions nor an infinite frequency tail.

### Theorem 1.2 in both orientations

The resulting estimate applies for all `X ≥ 0` and `1 ≤ P ≤ H`. The endpoints
of the interval of integers may be anywhere in `[-2X,2X]`. The other
interval is arbitrary and is intersected with the dyadic range of the
other modulus. It costs two binary comparisons, each with a logarithmic
loss. The same proof works for a prescribed nonempty subfamily of pairs
of intervals. The supremum over that family is taken inside both sums,
so every root has its own choice.

For `K = H³P` and `B = √(P/H)+(H³/P⁴)^(1/16)` take `r = floor H`,
`δ = B+(KB)^(2/3)X^(1/3)/K`, `N = 2r+1` and `j = ceil(Nδ)`. Then
`H B² ≥ 1` gives `1/j ≤ δ` and `j/N ≤ 2δ`. Since `δ³ ≥ B² X/K`,
multiplying the window multiplier by `B √(1+2|h|X/K)` costs at most
`3δ`. The total price is `Kδ` up to the allowed small power. The
frequency range actually tested is `1 ≤ |h| ≤ floor H`. No transition
between large and small X is needed.

### A weaker input suffices for §2

We prove the convergence of the distribution functions of the logarithmic
prime measures uniformly on [0,1], for any integral polynomial irreducible
over the rationals. We do not need the prime ideal theorem or the stronger
auxiliary assertion (pit). The input is the asymptotic count of integral
ideals of bounded norm in Mathlib and Chebyshev's bound for rational primes.

Indeed the logarithm of the norm, summed over all nonzero ideals of norm
up to n, is asymptotic to `c n log n`. The elementary inequality
`log(n/t) ≤ ε n/t + |log ε|` controls the loss using the harmonic ideal sum.
On expanding the logarithm over prime ideals, the contribution of the first
power of each prime ideal P is its logarithmic norm times the number of
ideals of norm at most `n/NP`. Uniformly in P this count is
`c n/NP + O(ε n/NP + C(ε))`. The sum of the constant errors costs
`O_ε(n)` by Chebyshev. Higher powers and higher residue degrees are controlled
by the convergent sum of `log(p)/p²`. Letting ε go to zero gives the required
first logarithmic moment. The transfer from degree-one primes to polynomial
roots uses the integral normalization and conductor argument from
PolynomialVisits.

### Distinct lists and local densities

The product limit is proved for an arbitrary finite index type and any
subset of active coordinates. On inserting a coordinate we discard at
most one prime per previous coordinate, each costing at most a constant
divided by log Z in the product of local densities. This estimate is
uniform over the already chosen list. The total on ordered lists has no
permutation divisor.

### No separate estimate for d dividing m in §2

Once the first primes are fixed, each forbidden last prime d can be
removed with the interval (d−1,d]. Thus a row is charged at most one
whole interval and one singleton per previously selected prime. This
uses exactly the freedom in Theorem 1.2. It avoids any lower cutoff on
the size of the final prime for removing coincidences.

For a box, take r to be the sum of the upper endpoints in the first
coordinates and s the upper endpoint of the remaining coordinate.
`K B = M^(5/6)P^(3/2)+M^(17/16)P^(3/4)` is increasing in both sizes.
Consequently we can work up to `5r+9s < 6` and `17r+12s < 16` in the same
estimate, without first requiring the whole box to be on one side of
`r+s = 1`. On dyads with H below 2 or P above H the trivial estimate
suffices. The resulting open set is invariant under permutation of the
indices once we allow any choice of final coordinate.

### §2. Lemma 2.1

The normalized average `Mass.nu` uses the actual number of integers in
the dyadic interval. The integrals are Lebesgue integrals on the closed
unit cube, with boundedness and almost-everywhere continuity for a
Riemann integrable test. The mesh proof uses half-open tiles and the
infimum on each tile whose upper vertex lies in the open region.
Uniform approximation of the support keeps all negative values under
control. Applying the same argument to the negative test gives the
upper bound. A nonnegative test only needs continuity at the points
where it is positive.

The admissible region can be the union over all choices of the last
coordinate, together with the simplex. Compactly supported signed
tests may cross the common face. The lower limit is taken in the
extended reals so that the statement includes the unbounded case
for the sequence of observations.

### §2. Multiplicities and the final cutoff

A single cap on exponents works for the whole interval at a given prime.
Summing up to one more than the integer part of `3 log Z / log p`
costs at most four times the uniform root bound in rounding errors,
after multiplication by the weight of the prime. The higher main terms
are bounded by twice that root bound times the convergent square sum,
divided by `log Z`. This proves the claimed mean without a separate
exceptional event for the first prime power above Z.

Take C at least two, so `n ≤ Z`. The contribution of the large prime
factors is then at most `2(1+c)` on the complement of the desired
event, with no error term at this step. The only remaining error
comes from replacing the normalized size of the cubic by three.
Absolute values allow both leading signs.

### §2. An exact finite reduction

`Mass.density_reduction` converts any lower bound for the mean
positive part of `Y−1` to the stated type of lower density. The last
limit uses the interval length, as in Theorem 1.1. The factor
`1−2c` is retained. The largest prime divisor at 1 is defined to be 1.

The proof of `Mass.gain_mean` places the last prime in the first
coordinate of the longer list. The part up to total mass one and the
additional triangle can be taken together, with the upper limit
`min ((6−5r)/9) ((16−17r)/12)`. Its open interior also covers their
common face. The eligible set excludes all previously selected primes
before the subtraction is made.

### §2. Three choices and a different division point

The proof of `Mass.gain_mean` permits a change of weight provided
that the extra prime and the subtraction use exactly the same weight.
We use positive tangent lines below the three rational functions on
the indicated ranges. Their errors have explicit nonnegative quadratic
factors. This gives polynomial integrands after the last prime
is integrated out.

The separation between the two intervals in the second row is now
`12/31`. Twice this number is exactly the abscissa of the apex of
the triangle. Disjointness and the upper charges from the original
calculation still hold. `Charge.surplus_bound` deducts the small
prime already chosen in the third row. It covers the empty list
and a zero total above a quarter.

### §2. Cancellation in the limiting integral

The integral of the test with the extra prime is computed by Fubini.
After the subtraction the factor multiplying the test is precisely
the height of the triangle. The proof checks the null boundaries for the
two individual coordinates and their sum. Each subtraction is supported
in the closed simplex with margin one fifth. The nonnegative tests that
include the extra prime use the full open domain from Lemma 2.1.

### §2. Exact evaluation and Theorem 1.1

The shear taking (x,y) to (x,x+y) preserves Lebesgue measure. Fubini
reduces the second integral to the length
`min (12/31) (r−12/31) − 1/4` and the third to an integral in x
from 11/20 to 3/4. Both formulae change at most at the apex 24/31.
On each side the integrand is a polynomial of degree at most three,
so the three-point Simpson formula is exact. The proof derives that
formula by integrating the monomials.

The resulting lower bound for the mean surplus is the rational number
`243952149508382720 / 606869450187875558451`, strictly greater than
`1/2488`, which exceeds the published `149/372000`.
Thus `0 ≤ c < 1/4976` suffices for the simpler bound with numerator
`1/2488 − 2c` and denominator `1 − 2c`. At `c = 1/5000` this gives
strictly more than `1/518126`. Keeping the exact coefficient gives
strictly more than `1/503689`. The original `1/1859256` follows
independently from the published formula, with the original exponent
range. No optimality claim is made.

### §1. Two consequences of Theorem 1.2

The same bound for the sum of individual suprema holds when both
coefficients are bounded by a fixed nonnegative real power of the
divisor function on their respective moduli. Take absolute values of
the outer weight. The exponent in the bound is divided into three
equal parts, for the two weights and for the maximal theorem.

On each compact subset of the open triangle we obtain a uniform
saving `X^(1−η)` even with those divisor weights, and in both directions.
For a point (r,s) in the compact set, the proof uses the upper bounds
`H³ ≤ X^r` and `P ≤ X^s`, so the two scales need not be exact powers.
