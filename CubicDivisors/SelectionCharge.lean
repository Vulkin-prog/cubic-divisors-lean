module

public import CubicDivisors.BoxErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing an error at each product of selected primes -/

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

theorem charge (hz : 1 < Z) (ha : Permitted A Z)
    {S : Finset (ι → ℕ)} {T : Finset ℕ} (hs : S ⊆ ordered U A)
    (ht : ∀ v ∈ S, number U v ∈ T)
    {f : (ι → ℕ) → ℝ} {g : ℕ → ℝ}
    (hg : ∀ m ∈ T, 0 ≤ g m) (he : ∀ v ∈ S, |f v| ≤ g (number U v)) :
    |∑ v ∈ S, weight Z U v * f v| ≤ (choices ι:ℝ) * ∑ m ∈ T, g m := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← sum_fiberwise_of_maps_to ht,mul_sum]
  refine sum_le_sum fun m hm => ?_
  let V := S.filter fun v => number U v = m
  have hc : V.card ≤ choices ι :=
    representations ha ((filter_subset _ _).trans hs) (fun _ hv => (mem_filter.mp hv).2)
  refine (sum_le_sum (g:=fun _ => g m) ?_).trans ?_
  · intro v hv
    obtain ⟨hv',hv''⟩ := mem_filter.mp hv
    rw [abs_mul,abs_of_pos (weight_pos hz ha (hs hv')),← hv'']
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le hz ha (hs hv'))).trans (he v hv')
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hg m hm)

theorem low_error (hf : Cubic F) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (X Z : ℝ) (U : Finset ι) (lo hi : ι → ℝ), 0 ≤ X → 1 < Z →
      |discrepancy F X Z U (bands Z lo hi)| ≤ B*Z^(∑ i ∈ U, hi i) := by
  obtain ⟨B,hB,h⟩ := roots_uniform hf ι
  refine ⟨choices ι*B,by positivity,?_⟩
  intro X Z U lo hi hx hz
  let R := Z^(∑ i ∈ U, hi i)
  have he := bands_permitted Z lo hi
  have ht (v) (hv : v ∈ ordered U (bands Z lo hi)) : number U v ∈ Icc 1 ⌊R⌋₊ :=
    mem_Icc.mpr ⟨number_pos he hv,(Nat.le_floor_iff' (number_pos he hv).ne').mpr
      (number_le hz hv)⟩
  refine (charge hz he (Subset.refl _) ht (f:=fun v => error F X (number U v))
    (g:=fun _ => B) (fun _ _ => by positivity) (fun v hv => (error_le F hx (number_pos he hv)).trans
      (h _ _ _ _ he hv))).trans ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have hr : 0 ≤ R := by unfold R;positivity
  rw [mul_comm _ B,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by positivity)

end Mass

end
end
end Cubics
