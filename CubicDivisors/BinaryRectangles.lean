module

public import CubicDivisors.BinaryScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint decomposition of the error and uniform control on rectangles -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

theorem last_split (F : ℤ[X]) (X : ℝ) (hz : 1 < Z) (hs : s ≤ 1) (a : ℝ)
    (m : ℕ) (T : Finset ℕ) :
    (∑ p ∈ band Z a s \ T, mass Z p * error F X (m*p)) =
    ∑ k ∈ scales Z s, ∑ p ∈ (dyad (size k) ∩ band Z a s) \ T,
      mass Z p * error F X (m*p) := by
  have he (p) (hp : p ∈ band Z a s \ T) : 1 < p ∧ (p:ℝ) ≤ Z^s := by
    have hu := mem_band.mp (mem_sdiff.mp hp).1
    have h := (mem_primes.mp hu.1).1
    exact ⟨h.one_lt,(mass_le hz h).mp hu.2.2⟩
  rw [by_scales (band Z a s \ T) id _ hz hs he]
  refine sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl
  ext p
  constructor
  · intro hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hc,hd⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hb,hc⟩,hd⟩
  · intro hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hc,hd⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,hb⟩,hc⟩

theorem rectangles (F : ℤ[X]) (X : ℝ) (hz : 1 < Z) (hi' : i ∉ U) (hu : U.Nonempty)
    (hs : hi i ≤ 1) (hr : (∑ j ∈ U, hi j) ≤ 1) (lo : ι → ℝ) :
    discrepancy F X Z (insert i U) (bands Z lo hi) =
      ∑ k ∈ scales Z (∑ j ∈ U, hi j), ∑ j ∈ scales Z (hi i),
        rectangle F X Z (size k) (size j) U (bands Z lo hi) (band Z (lo i) (hi i)) := by
  have ha := bands_permitted Z lo hi
  rw [split_error F X Z hi',by_scales (ordered U (bands Z lo hi)) (number U) _ hz hr
    (fun _ hv => ⟨number_large ha hv hu,number_le hz hv⟩)]
  refine sum_congr rfl fun k _ => ?_
  unfold rectangle
  rw [sum_comm (s:=scales Z (hi i))]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum,bands,last_split F X hz hs (lo i) (number U v) (U.image v)]

theorem size_cube (M : ℝ) (hm : 0 ≤ M) : (M^(1/3:ℝ))^3 = M := by
  rw [← rpow_mul_natCast hm,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]

theorem local_rectangles (hf : Cubic F) (hε : 0 < ε) (U : Finset ι) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X Z r s : ℝ) (A : ι → Finset ℕ) (S : Finset ℕ),
      0 ≤ X → X ≤ Z → 2 ≤ Z → r ≤ 1 → s ≤ 1 →
      rate r s < 1 → Permitted A Z → S ⊆ primes Z →
      ∀ k ∈ scales Z r, ∀ j ∈ scales Z s,
      |rectangle F X Z (size k) (size j) U A S| ≤ D*Z^ε*Z^liftRate r s := by
  obtain ⟨D,hD,h⟩ := rectangle_saving hf hε U
  refine ⟨D,hD,?_⟩
  intro X Z r s A S hx hx' hz hr hs hl ha ha' k hk j hj
  have ht := size_one k
  have hu := size_cube (size k) (zero_le_one.trans ht)
  simpa only [hu] using h X Z ((size k)^(1/3:ℝ)) (size j) r s A S hx hx' hz
    (by positivity) (size_one j) hr hs (hu.le.trans (mem_filter.mp hk).2)
    (mem_filter.mp hj).2 hl ha ha'

end Mass

end
end
end Cubics
