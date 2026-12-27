module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Two divisors of cubic polynomial values and the largest prime factor

The main assertions are the lower density in §1, the maximal estimate
in both directions and the exponential sum. The stronger coefficient
is a lower bound obtained from explicit polynomial integrals. The
density uses the length X. The list averages use the exact sample size.

All statements here depend only on Mathlib. The integer intervals are
open on the left and closed on the right. Every modulus uses all its
roots, represented by the integers from zero to one less than itself.

The definitions of the cubic and index forms and the equivalence of
the triangle inequalities are adapted from Brice Pouly's original
checks (CC BY 4.0). See NOTICE for the source and license.
-/
open Finset Real MeasureTheory Filter
open FourierTransform
open scoped Classical Polynomial Topology ContDiff

@[expose] public section
noncomputable section

namespace Cubics
namespace Summation
/-- An integral cubic irreducible over the rationals, with no condition on the leading coefficient. -/
structure Cubic (F : ℤ[X]) : Prop where
  degree : F.natDegree = 3
  irred : Irreducible (F.map (Int.castRingHom ℚ))
end Summation
namespace Interval
/-- Ordered real endpoints representing the half-open interval (lo, hi]. -/
structure Span where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
end Interval
namespace Interval.Span
/-- Membership in the real interval. -/
def contains (I : Span) (x : ℝ) := I.lo < x ∧ x ≤ I.hi
/-- Integers from floor(lo)+1 through floor(hi). -/
def integers (I : Span) := Ioc ⌊I.lo⌋ ⌊I.hi⌋
/-- Length in the real variable. -/
def length (I : Span) := I.hi - I.lo
/-- Integer points congruent to z modulo n. -/
def count (I : Span) (n z : ℕ) :=
  (I.integers.filter (fun x => (z:ℤ) ≡ x [ZMOD (n:ℤ)])).card
/-- Discrepancy relative to real length divided by n. -/
def error (I : Span) (n z : ℕ) := (I.count n z:ℝ) - I.length/n
end Interval.Span
namespace Separation
variable {X Y : Type*}
/-- Products pay the product of their sup bounds. Absolutely integrable superpositions pay the integrated cost. Budgets may increase. -/
inductive Cost : (X → Y → ℂ) → ℝ → Prop
  | tensor (f : X → ℂ) (g : Y → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : ∀ x, ‖f x‖ ≤ a) (hg : ∀ y, ‖g y‖ ≤ b) :
      Cost (fun x y ↦ f x * g y) (a*b)
  | integral (F : ℝ → X → Y → ℂ) (K : ℝ → ℝ)
      (h : ∀ u, Cost (F u) (K u)) (hK : Integrable K)
      (hF : ∀ x y, Integrable (fun u ↦ F u x y)) :
      Cost (fun x y ↦ ∫ u, F u x y) (∫ u, K u)
  | mono {F : X → Y → ℂ} {A B : ℝ} (h : Cost F A) (hle : A ≤ B) : Cost F B
end Separation
end Cubics

namespace CubicValues

open Cubics.Summation (Cubic)
open Cubics.Interval (Span)
open Cubics.Separation (Cost)
variable {F : ℤ[X]} {c C ε : ℝ} {q : ℕ}
/-- Positive integers strictly above P and at most twice P, for P nonnegative. -/
def dyad (P : ℝ) : Finset ℕ := Ioc ⌊P⌋₊ ⌊2*P⌋₊
/-! ## The density in Theorem 1.1 -/
namespace Mass
/-- Absolute value of F at the positive integer n. -/
def value (F : ℤ[X]) (n : ℕ) := (F.eval (n:ℤ)).natAbs
/-- Largest prime divisor, with value one at one. -/
def greatest (m : ℕ) := max 1 (m.primeFactors.sup id)
/-- The largest prime divisor exceeds the real power of n with exponent 1+c. -/
def qualifies (F : ℤ[X]) (c : ℝ) (n : ℕ) :=
  (n:ℝ)^(1+c) < (greatest (value F n):ℝ)
/-- Qualifying integers in the dyadic interval. -/
def successes (F : ℤ[X]) (X c : ℝ) := (dyad X).filter (qualifies F c)
/-- Number of successes divided by the real length X. -/
def relative (F : ℤ[X]) (X c : ℝ) := ((successes F X c).card:ℝ) / X
end Mass
namespace Charge
open Mass
/-- Published lower density on its full exponent range. -/
theorem theorem_1_1 (hf : Cubic F) (ht : 0 ≤ c) (hu : c < 149/744000) :
    (149/372000-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop := by sorry
/-- Published numerical consequence for c equal to 1/5000. -/
theorem density_example (hf : Cubic F) :
    1/1859256 ≤ liminf (fun X => relative F X (1/5000)) atTop := by sorry
/-- Exact integral of the three affine minorants, with the dividing point 12/31. -/
def threshold : ℝ := 243952149508382720 / 606869450187875558451
/-- Bound with the exact coefficient, positive when twice c lies below it. -/
theorem exact_density (hf : Cubic F) (ht : 0 ≤ c) (hu : 2*c < 1) :
    (threshold-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop := by sorry
/-- Simpler stronger lower bound up to the open endpoint 1/4976. -/
theorem improved_density (hf : Cubic F) (ht : 0 ≤ c) (hu : c < 1/4976) :
    (1/2488-2*c)/(1-2*c) < liminf (fun X => relative F X c) atTop := by sorry
/-- Numerical consequence of the simpler bound. -/
theorem improved_strict (hf : Cubic F) :
    1/518126 < liminf (fun X => relative F X (1/5000)) atTop := by sorry
/-- Numerical consequence of retaining the exact integral. -/
theorem improved_example (hf : Cubic F) :
    1/503689 < liminf (fun X => relative F X (1/5000)) atTop := by sorry
end Charge
/-! ## Complete roots and the two weighted estimates -/
namespace PolynomialVisits
/-- Representatives below q of roots of the translate by s. -/
def congruenceRoots (P : ℤ[X]) (s : ℤ) (q : ℕ) : Finset ℕ :=
  (range q).filter fun x ↦ (q:ℤ) ∣ P.eval ((x:ℤ)+s)
end PolynomialVisits
namespace Summation
open CubicValues.PolynomialVisits
/-- All the roots, with no restriction on the derivative or common factors. -/
def res (F : ℤ[X]) (m : ℕ) := congruenceRoots F 0 m
end Summation
namespace Blocks
/-- The sum of the two error terms, with first modulus scale H cubed. -/
def errorSize (H P : ℝ) := √(P/H)+(H^3/P^4)^(1/16:ℝ)
end Blocks
namespace Expansion
open Summation
/-- The coefficient has norm at most one on the relevant roots. -/
def rootWeight (F : ℤ[X]) (M : ℝ) (α : ℕ → ℕ → ℂ) :=
  ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ 1
end Expansion
namespace Separation
open Complex (I)
/-- The real additive phase with period one. -/
def wave (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)
end Separation
namespace Lattice
/-- The additive phase at x divided by n. -/
def ec (n : ℕ) (x : ℤ) := Separation.wave (x/(n:ℝ))
end Lattice
namespace Expansion
open Blocks CubicValues.Lattice Summation
/-- Weighted exponential sum, counting every full root even at shared factors. -/
theorem theorem_1_3 (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H P : ℝ), 2 ≤ H → 1 ≤ P → P ≤ H →
      ∀ h : ℤ, h ≠ 0 → |(h:ℝ)| ≤ H^3*P → ∀ α β : ℕ → ℕ → ℂ,
      rootWeight F (H^3) α → rootWeight F P β →
    ‖(∑ m ∈ dyad (H^3), ∑ d ∈ dyad P, ∑ z ∈ res F (m*d),
      α m (z%m) * β d (z%d) * ec (m*d) (h*z))‖ ≤ C * H^ε * (H^3*P) * errorSize H P := by sorry
end Expansion
namespace Mass
/-- The open region above total logarithmic mass one. -/
def triangle (r s : ℝ) :=
  0 < r+s-1 ∧ r+s-1 < min ((r/3-s)/2) ((4*s-r)/16)
end Mass
/-- Equivalence of the two descriptions of the open triangle. -/
theorem triangular_band (r s u : ℝ) (hu : u=r+s-1) :
    (0<u ∧ u<(r/3-s)/2 ∧ u<(4*s-r)/16) ↔
      (0<u ∧ u<1/93 ∧ (1+17*u)/5<s ∧ s<(1-5*u)/4) := by sorry
namespace Interval
open Mass Summation Expansion Blocks
/-- Both endpoints lie between minus twice X and twice X. -/
def Near (X : ℝ) (I : Span) := |I.lo| ≤ 2*X ∧ |I.hi| ≤ 2*X
/-- Subintervals of the stated dyadic ranges for the integer and column variables. -/
def Allowed (X P : ℝ) (I J : Span) :=
  X ≤ I.lo ∧ I.hi ≤ 2*X ∧ P ≤ J.lo ∧ J.hi ≤ 2*P
/-- A nonempty family with bounded integer-interval endpoints. -/
def Within (X : ℝ) (W : Span → Span → Prop) : Prop :=
  (∃ I J, W I J) ∧ ∀ I J, W I J → Near X I
/-- The subtype of ordered interval pairs selected by the family. -/
abbrev Options (W : Span → Span → Prop) := {p : Span × Span // W p.1 p.2}
/-- Weighted discrepancy at a fixed first modulus and root. -/
def delta (F : ℤ[X]) (P : ℝ) (β : ℕ → ℕ → ℂ) (m x : ℕ) (I J : Span) :=
  ∑ d ∈ (dyad P).filter (fun d : ℕ => J.contains d), ∑ z ∈ res F (m*d) with z%m=x,
    β d (z%d) * (I.error (m*d) z:ℂ)
/-- Sum of separate suprema over the permitted pairs of intervals. -/
def maximal (F : ℤ[X]) (M P : ℝ) (β : ℕ → ℕ → ℂ) (W : Span → Span → Prop) :=
  ∑ m ∈ dyad M, ∑ x ∈ res F m, ⨆ p : Options W, ‖delta F P β m x p.val.1 p.val.2‖
/-- The two contributions in the maximal estimate. -/
def cost (K B X : ℝ) := K*B + (K*B)^(2/3:ℝ)*X^(1/3:ℝ)
/-- Both maximal bounds. P may start at one and X at zero. -/
theorem theorem_1_2 (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      (∀ β, rootWeight F P β →
        maximal F (H^3) P β (Allowed X P) ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) ∧
      (∀ α, rootWeight F (H^3) α →
        maximal F P (H^3) α (Allowed X (H^3)) ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) := by sorry
/-- Arbitrary families of interval pairs with the indicated endpoint bounds. -/
theorem maximal_strong (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      ∀ W : Span → Span → Prop, Within X W →
      (∀ β, rootWeight F P β →
        maximal F (H^3) P β W ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) ∧
      (∀ α, rootWeight F (H^3) α →
        maximal F P (H^3) α W ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) := by sorry
/-- Bound by a fixed power of the number of positive divisors. -/
def divisorWeight (F : ℤ[X]) (M A : ℝ) (α : ℕ → ℕ → ℂ) :=
  ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ (m.divisors.card:ℝ)^A
/-- Sum of individual suprema with the outer coefficient in absolute value. -/
def doubleMax (F : ℤ[X]) (M P : ℝ) (α β : ℕ → ℕ → ℂ) (W : Span → Span → Prop) :=
  ∑ m ∈ dyad M, ∑ x ∈ res F m, ‖α m x‖ *
    ⨆ p : Options W, ‖delta F P β m x p.val.1 p.val.2‖
variable {A : ℝ} {S : Set (ℝ × ℝ)}
/-- Divisor weights on both moduli and both orientations. -/
theorem weighted_maximal (hf : Cubic F) (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      ∀ W : Span → Span → Prop, Within X W →
      ∀ α β, divisorWeight F (H^3) A α → divisorWeight F P A β →
        doubleMax F (H^3) P α β W ≤ B*H^ε * cost (H^3*P) (errorSize H P) X ∧
        doubleMax F P (H^3) β α W ≤ B*H^ε * cost (H^3*P) (errorSize H P) X := by sorry
/-- Uniform power saving over compact subsets of the extra triangle. -/
theorem compact_saving (hf : Cubic F) (ha : 0 ≤ A) (hk : IsCompact S)
    (hs : ∀ z ∈ S, triangle z.1 z.2) :
    ∃ η B : ℝ, 0 < η ∧ 1 ≤ B ∧ ∀ H P X r s : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H →
      1 < X → (r,s) ∈ S → H^3 ≤ X^r → P ≤ X^s →
      ∀ W : Span → Span → Prop, Within X W →
      ∀ α β, divisorWeight F (H^3) A α → divisorWeight F P A β →
        doubleMax F (H^3) P α β W ≤ B*X^(1-η) ∧ doubleMax F P (H^3) β α W ≤ B*X^(1-η) := by sorry
end Interval
/-! ## Prime powers, logarithmic averages and Lemma 2.1 -/
namespace Summation
/-- Positive degree and separability over the rationals. -/
def Local (F : ℤ[X]) :=
  F.natDegree ≠ 0 ∧ (F.map (Int.castRingHom ℚ)).Separable
/-- A single bound on the number of roots for all positive prime powers. -/
theorem Local.powers (h : Local F) :
    ∃ C : ℕ, ∀ {p k : ℕ}, p.Prime → 0 < k → (res F (p^k)).card ≤ C := by sorry
/-- Subpower growth on arbitrary positive moduli. -/
theorem Local.bound (h : Local F) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ((res F n).card:ℝ) ≤ K * (n:ℝ)^ε := by sorry
end Summation
namespace Mass
open Summation
/-- Uniform cumulative convergence of the normalized, weighted prime measures. -/
theorem logarithmic (hf : Cubic F) (hε : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(∑ p ∈ ⌊Z^t⌋₊.primesLE, ((res F p).card:ℝ)*(log p / p))/log Z - t| ≤ ε := by sorry
end Mass
namespace Mass
/-- Primes not exceeding Z. -/
def primes (Z : ℝ) := ⌊Z⌋₊.primesLE
/-- The ratio of log p to log Z. -/
def mass (Z : ℝ) (p : ℕ) := log p / log Z
/-- Mass of the prime with its multiplicity in m. -/
def portion (Z : ℝ) (m p : ℕ) := (m.factorization p:ℝ) * mass Z p
/-- Logarithmic mass of small prime factors counted with multiplicity. -/
def supply (Z : ℝ) (m : ℕ) := ∑ p ∈ primes Z, portion Z m p
/-- Uniform average over the actual sample of integers. -/
def average (X : ℝ) (g : ℕ → ℝ) := (∑ n ∈ dyad X, g n) / (dyad X).card
/-- Nonzero values, an upper bound by the cube of C times X, and a lower bound by half the cube of X. -/
def Scaled (F : ℤ[X]) (X C : ℝ) :=
  ∀ n ∈ dyad X, value F n ≠ 0 ∧ (value F n:ℝ) ≤ (C*X)^3 ∧ X^3 ≤ 2 * value F n
/-- Existence of a fixed admissible scale. -/
theorem scaling (hf : Cubic F) : ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ X in atTop, Scaled F X C := by sorry
/-- The mean mass with multiplicities tends to one. -/
theorem supply_limit (hf : Cubic F) (hc : 2 ≤ C) (h : ∀ᶠ X in atTop, Scaled F X C) :
    Tendsto (fun X => average X fun n => supply (C*X) (value F n)) atTop (𝓝 1) := by sorry
/-- Set of prime divisors at most Z. -/
def small (Z : ℝ) (m : ℕ) := (primes Z).filter fun p => p ∣ m
/-- Integers in the interval whose polynomial value is divisible by m. -/
def hits (F : ℤ[X]) (X : ℝ) (m : ℕ) :=
  (dyad X).filter fun n : ℕ => (m:ℤ) ∣ F.eval n
end Mass
namespace Mesh
variable {ι : Type*}
/-- Product of half-open coordinate intervals. -/
def cell (a b : ι → ℝ) := Set.univ.pi fun i => Set.Ioc (a i) (b i)
/-- The half-open unit cube, omitting the lower faces. -/
def cube (ι : Type*) := cell (0:ι → ℝ) 1
/-- The closed unit cube, with product Lebesgue measure in the integrals. -/
def closed (ι : Type*) := Set.Icc (0:ι → ℝ) 1
end Mesh
namespace Mass
open Mesh
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι}
variable {G : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {R : ℝ}
/-- Ordered tuples with distinct entries on U, extended by one off U. -/
def ordered (U : Finset ι) (A : ι → Finset ℕ) :=
  (Fintype.piFinset (fun i => if i ∈ U then A i else {1})).filter fun v => Set.InjOn v U
/-- Product of the selected primes. -/
def number (U : Finset ι) (v : ι → ℕ) := ∏ i ∈ U, v i
/-- Product of their individual logarithmic masses. -/
def weight (Z : ℝ) (U : Finset ι) (v : ι → ℕ) := ∏ i ∈ U, mass Z (v i)
/-- Vector of logarithmic masses. -/
def point (Z : ℝ) (v : ι → ℕ) := fun i => mass Z (v i)
/-- Weighted test summed over tuples of distinct primes and all occurrences of their product. -/
def total (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :=
  ∑ v ∈ ordered (univ:Finset ι) (fun _ => primes Z),
    weight Z univ v * ((hits F X (number univ v)).card:ℝ) * G (point Z v)
/-- The ordered list measure applied to the test, with sample-size normalization. -/
def nu (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) := total F X Z G / (dyad X).card
/-- Distinct ordered selections from a common finite set. -/
def picks (ι : Type*) [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :=
  ordered (univ:Finset ι) (fun _ => P)
/-- The corresponding test sum on a given prime list. -/
def draw (Z : ℝ) (P : Finset ℕ) (G : (ι → ℝ) → ℝ) :=
  ∑ v ∈ picks ι P, weight Z univ v * G (point Z v)
/-- Equality with the uniform average of the pointwise sums. -/
theorem nu_draw (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :
    nu F X Z G = average X (fun n => draw Z (small Z (value F n)) G) := by sorry
/-- Sum of all logarithmic sizes except the distinguished coordinate. -/
def rest (i : ι) (x : ι → ℝ) := ∑ j ∈ univ.erase i, x j
/-- Below total one or under both linear constraints for some distinguished coordinate. -/
def admissible (x : ι → ℝ) :=
  (∑ i, x i) < 1 ∨ ∃ i, 5*rest i x+9*x i < 6 ∧ 17*rest i x+12*x i < 16
/-- Union of the admissible open regions. -/
def region (ι : Type*) [Fintype ι] [DecidableEq ι] := {x : ι → ℝ | admissible x}
/-- Simplex with a fixed margin. Boundedness and a.e. continuity express the Lebesgue criterion. -/
theorem lemma_2_1_simplex (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ closed ι, |G x| ≤ R)
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt G (closed ι) x)
    (hε : 0 < ε) (hs : ∀ x ∈ closed ι, G x ≠ 0 → (∑ i, x i) ≤ 1 - ε) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by sorry
/-- Continuous tests supported on a compact subset of the extra triangle. -/
theorem lemma_2_1_triangle (hf : Cubic F) (hc : 1 ≤ C) (hG : ContinuousOn G (closed ι))
    (hk : IsCompact S) (hs : ∀ x ∈ S, triangle (rest i x) (x i))
    (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by sorry
/-- Lower limit on an open subset for nonnegative tests. -/
theorem lemma_2_1_open (hf : Cubic F) (hc : 1 ≤ C)
    (hG : ∀ x ∈ closed ι, 0 ≤ G x ∧ G x ≤ R) (ho : IsOpen S)
    (hs : S ⊆ region ι) (hcont : ContinuousOn G S)
    (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    (((∫ x in closed ι, G x) : ℝ) : EReal) ≤
      liminf (fun X => (nu F X (C*X) G : EReal)) atTop := by sorry
/-- Signed Riemann integrable tests supported on a compact subset of the union. -/
theorem compact_tests (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ closed ι, |G x| ≤ R)
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt G (closed ι) x)
    (hk : IsCompact S) (hs : S ⊆ region ι) (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by sorry
/-- Nonnegative tests continuous where positive, with an extended-real lower limit. -/
theorem lower_limit (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ cube ι, 0 ≤ G x ∧ G x ≤ R)
    (hs : ∀ x ∈ cube ι, G x ≠ 0 → admissible x ∧ ContinuousWithinAt G (cube ι) x) :
    (((∫ x in closed ι, G x) : ℝ) : EReal) ≤
      liminf (fun X => (nu F X (C*X) G : EReal)) atTop := by sorry
end Mass
/-! ## Energy, the bilinear corollary and the exchange estimate -/
/-- Greatest common divisor of q and the absolute value of the step. -/
def common (q : ℕ) (j : ℤ) := q.gcd j.natAbs
/-- Progression value modulo q. -/
def linear (q : ℕ) (B j : ℤ) (x : ℕ) : ZMod q := B + j*x
/-- Indices from one to N where the progression value is a unit. -/
def kept (q N : ℕ) (B j : ℤ) := (Icc 1 N).filter fun x ↦ IsUnit (linear q B j x)
/-- Modular inverse at a retained index. -/
def inverseAt (q : ℕ) (B j : ℤ) (x : ℕ) := (linear q B j x)⁻¹
/-- Sum of two entries of a sequence in the residue ring. -/
def level (u : ℕ → ZMod q) (p : ℕ × ℕ) := u p.1 + u p.2
/-- Ordered quadruples giving equal sums. -/
def collisions (S : Finset ℕ) (u : ℕ → ZMod q) :=
  ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun z ↦ level u z.2 = level u z.1
/-- Cardinality of the collision set. -/
def energy (S : Finset ℕ) (u : ℕ → ZMod q) : ℝ := (collisions S u).card
/-- Energy of the inverse progression, with all index multiplicities. -/
def progressionEnergy (q N : ℕ) (B j : ℤ) :=
  energy (kept q N B j) (inverseAt q B j)
/-- The progression bound under the published size and step restrictions. -/
theorem lemma_3_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 2 ≤ q → j ≠ 0 → 0 < N →
      100*N ≤ q / q.gcd (j^2).natAbs →
      progressionEnergy q N B j ≤
        K*q^ε * (common q j:ℝ)^4 * ((N:ℝ)^2 + (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) := by sorry
/-- One gcd in the second term for arbitrary steps and all lengths through q. -/
theorem energy_strong {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 0 < N → N ≤ q →
      progressionEnergy q N B j ≤
        K*q^ε * ((N:ℝ)^2 + (common q j:ℝ) * (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) := by sorry
/-- Arbitrary positive lengths with an extra main term for long progressions. -/
theorem energy_all {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 0 < q → 0 < N →
      progressionEnergy q N B j ≤
        K*q^ε * ((N:ℝ)^2 + (common q j:ℝ) * (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) +
        (common q j:ℝ)*(N:ℝ)^4/q := by sorry
section
variable [NeZero q]
/-- Additive character of the three-factor product. -/
def phase (a s x : ZMod q) := ZMod.stdAddChar (a*x*s)
/-- Sum of phases with one vector of complex coefficients. -/
def wave {ι : Type*} (T : Finset ι) (v : ι → ZMod q) (γ : ι → ℂ)
    (a s : ZMod q) : ℂ := ∑ x ∈ T, γ x * phase a s (v x)
/-- Bilinear form with a common sequence in the residue ring. -/
def bilinear (S : Finset ℕ) (u : ℕ → ZMod q) (α β : ℕ → ℂ) (a : ZMod q) :=
  ∑ x ∈ S, α x * wave S u β a (u x)
variable {a : ZMod q} {S : Finset ℕ} {α β : ℕ → ℂ}
/-- Finite orthogonality bound in terms of additive energy. -/
theorem bilinear_eighth (ha : IsUnit a) (u : ℕ → ZMod q)
    (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) (hβ : ∀ i ∈ S, ‖β i‖ ≤ 1) :
    ‖bilinear S u α β a‖^8 ≤ (S.card:ℝ)^8 * q * energy S u ^ 2 := by sorry
/-- Bilinear reciprocal sum on retained progression indices. -/
def reciprocalSum (N : ℕ) (B j : ℤ) (a : ZMod q) (α β : ℕ → ℂ) :=
  ∑ x ∈ kept q N B j, ∑ y ∈ kept q N B j, α x * β y *
    ZMod.stdAddChar (a * (linear q B j x * linear q B j y)⁻¹)
end
/-- Published bilinear bound. -/
theorem corollary_3_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) [NeZero q] (B j : ℤ)
      (a : ZMod q) (α β : ℕ → ℂ), 2 ≤ q → j ≠ 0 → 0 < N →
      100*N ≤ q / q.gcd (j^2).natAbs → IsUnit a →
      (∀ i ∈ kept q N B j, ‖α i‖ ≤ 1) → (∀ i ∈ kept q N B j, ‖β i‖ ≤ 1) →
      ‖reciprocalSum N B j a α β‖ ≤ K*q^ε*(N:ℝ)^2*(common q j:ℝ)*
        ((q:ℝ)/N^4+1/N)^(1/8:ℝ) := by sorry
/-- Stronger dependence on the gcd for all lengths through q. -/
theorem bilinear_strong {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) [NeZero q] (B j : ℤ)
      (a : ZMod q) (α β : ℕ → ℂ), 0 < N → N ≤ q → IsUnit a →
      (∀ i ∈ kept q N B j, ‖α i‖ ≤ 1) → (∀ i ∈ kept q N B j, ‖β i‖ ≤ 1) →
      ‖reciprocalSum N B j a α β‖ ≤ K*q^ε*(N:ℝ)^2*
        ((q:ℝ)/N^4+(common q j:ℝ)^2/N)^(1/8:ℝ) := by sorry
/-- Scale ratio for the exchange bound. -/
def ratio (H P Q : ℝ) := (H^3+Q)/P^4
namespace Exchange
variable {V : ℕ}
/-- All integers in the dyadic range coprime to q. -/
def moduli (P : ℝ) (q : ℕ) := (dyad P).filter fun p : ℕ ↦ IsUnit (p:ZMod q)
/-- Period p in the integer variable at modulus p. -/
def periodic (P : ℝ) (β : ℕ → ℤ → ℂ) :=
  ∀ p ∈ dyad P, Function.Periodic (β p) (p:ℤ)
/-- Common real interval and unit support for the row weights. -/
def supported (q : ℕ) (B l : ℤ) (w : ZMod V → ℤ → ℂ) (X Y : ℝ) :=
  ∀ c (x : ℤ), w c x ≠ 0 → X ≤ x ∧ (x:ℝ) ≤ Y ∧ IsUnit ((B+l*x:ℤ):ZMod q)
section
variable [NeZero q]
/-- Weighted phase in the exchange sum. -/
def summand (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ)
    (p : ℕ) (x : ℤ) := w p x * β p x *
      ZMod.stdAddChar (a*((p:ZMod q) * ((B+l*x:ℤ):ZMod q))⁻¹)
/-- The sum on the allowed moduli with the inner integer sum on finite support. -/
def exchangeSum (P : ℝ) (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ)
    (β : ℕ → ℤ → ℂ) := ∑ p ∈ moduli P q, ∑ᶠ x : ℤ, summand B l a w β p x
end
/-- The published exchange estimate, including translations and the class modulus V. -/
theorem lemma_4_1 (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H H₁ P X Y : ℝ) (V q : ℕ) [NeZero q]
      (B l A : ℤ) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ),
      2 ≤ H → 1 ≤ H₁ → H₁ ≤ H → H^(2/3:ℝ) ≤ P → P ≤ H →
      H^(5/2:ℝ) ≤ q → (q:ℝ) ≤ H^4 → Y-X ≤ C*H₁ → 0 < V →
      (A*l).natAbs.Coprime q →
      supported q B l w X Y → (∀ c x, ‖w c x‖ ≤ 1) →
      periodic P β → (∀ p ∈ dyad P, ∀ x, ‖β p x‖ ≤ 1) →
      ‖exchangeSum P B l (A:ZMod q) w β‖ ≤ K*H^ε*P*H₁*
        (√(P/H₁)+√(V:ℝ)*(((H^3+q)/P^4)^(1/16:ℝ))) := by sorry
/-- Only the bounds P at most q and q at most the fourth power of H are needed on q. -/
theorem exchange_strong (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H H₁ P X Y : ℝ) (V q : ℕ) [NeZero q]
      (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ),
      1 ≤ H₁ → H₁ ≤ H → 1 ≤ P → P ≤ H → P ≤ q → (q:ℝ) ≤ H^4 →
      Y-X ≤ C*H₁ → 0 < V → IsUnit a → IsUnit (l:ZMod q) →
      supported q B l w X Y → (∀ c x, ‖w c x‖ ≤ 1) →
      periodic P β → (∀ p ∈ dyad P, ∀ x, ‖β p x‖ ≤ 1) →
      ‖exchangeSum P B l a w β‖ ≤ K*H^ε*P*H₁*
        (√(P/H₁)+√(V:ℝ)*ratio H P q^(1/16:ℝ)) := by sorry
end Exchange
/-! ## Separation of phases and an auxiliary primitive-pair count -/
namespace Separation
variable {X Y ι : Type*} {A B R : ℝ} {F : X → Y → ℂ}
variable {s : Finset ι} {x : ι → X} {y : ι → Y} {w : ι → ℂ} {f : ℝ → ℂ}
/-- The closed interval from one half to one. -/
abbrev half := Set.Icc (1/2 : ℝ) 1
/-- Both separation costs for the phase and the Fourier transform. -/
theorem lemma_6_1 :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      Cost (fun (x : Set.Icc (-R) R) (y : half) ↦ wave (x.val * y.val)) (C*√R)) ∧
    (∀ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : ℝ,
      Cost (fun x y : half ↦ 𝓕 Φ (σ*x.val*y.val)) (C*(1+|σ|)^(-A))) := by sorry
/-- Uniform estimate against arbitrary pairs of bounded factors on the sampled coordinates. -/
def Test (s : Finset ι) (x : ι → X) (y : ι → Y) (w : ι → ℂ) (B : ℝ) : Prop :=
  ∀ (f : X → ℂ) (g : Y → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
    ‖∑ i ∈ s, w i * (f (x i) * g (y i))‖ ≤ B
/-- Application of separation cost to finite bilinear tests. -/
theorem Cost.test (h : Cost F A) (ht : Test s x y w B) (hB : 0 ≤ B) :
    ‖∑ i ∈ s, w i * F (x i) (y i)‖ ≤ A*B := by sorry
/-- Integrable majorant for the shifted Gaussian. -/
def cover (u : ℝ) := exp 1 * exp (-(1/2:ℝ)*u^2)
/-- Absolute constant for the single-integral formula. -/
def gaussianRate := √(2/Real.pi) * exp (Real.pi^2) * (∫ u, cover u)
/-- Uniform cost with independent real maps of sizes at most R and one. -/
theorem wave_cost {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (hR : 1 ≤ R)
    (hf : ∀ x, |f x| ≤ R) (hg : ∀ y, |g y| ≤ 1) :
    Cost (fun x y ↦ wave (f x * g y)) (gaussianRate * √R) := by sorry
/-- Absolute value between one half and one. -/
def band (p : X → ℝ) : Prop := ∀ j, 1/2 ≤ |p j| ∧ |p j| ≤ 1
/-- Arbitrary signs of both factors in the rapid-decay estimate. -/
theorem rapid (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type*} (p : X → ℝ) (q : Y → ℝ),
      band p → band q → ∀ σ : ℝ,
      Cost (fun x y ↦ 𝓕 f (σ*p x*q y)) (C*(1+|σ|)^(-A)) := by sorry
end Separation
section
variable {R : Type*} [CommRing R]
/-- The monic form with the three lower coefficients. -/
def cubic (B C D x : R) : R := x ^ 3 + B * x ^ 2 + C * x + D
/-- The binary cubic index form. -/
def idx (B C D u v : R) : R :=
  u ^ 3 - 2*B*u^2*v + (B^2+C)*u*v^2 + (D-B*C)*v^3
end
namespace Lattice
/-- The monic polynomial has no rational root. -/
def Anisotropic (B C D : ℤ) : Prop :=
  ∀ r : ℚ, cubic (B:ℚ) C D r ≠ 0
end Lattice
namespace Summation
open CubicValues.Lattice
variable {B C₁ D : ℤ}
/-- Primitive pairs with index form divisible by d and of absolute value at most T cubed. -/
def Slice (B C₁ D : ℤ) (d : ℕ) (T : ℝ) (i : ℤ × ℤ) : Prop :=
  IsCoprime i.1 i.2 ∧ (d:ℤ) ∣ idx B C₁ D i.1 i.2 ∧ |((idx B C₁ D i.1 i.2:ℤ):ℝ)| ≤ T^3
/-- Uniform count for the primitive pairs with bounded second coordinate. -/
theorem projective_area (ha : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U T : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ)),
      1 ≤ 2*U → 0 < T → 0 < d →
      (∀ i ∈ S, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) →
      (S.card:ℝ) ≤ C*(4*U*d)^ε*(1+T^2/d) := by sorry
end Summation
end CubicValues
end
end
