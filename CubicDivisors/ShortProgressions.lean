module

public import CubicDivisors.ExceptionalCount
public import CubicDivisors.ReciprocalEnergy
public import CubicDivisors.NonlinearCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy from the two types of level, with asymmetrically chosen boxes -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

include hq hN in
theorem fits_period (hm : 2 * (common q j:ℝ) ≤ scale q N) : N ≤ period q j := by
  have hg := common_one hq j
  have h₀ : (common q j:ℝ) ≤ scale q N ^ 2 := by
    nlinarith [sq_nonneg (scale q N - 1)]
  have he := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) N)
  rw [scale_sq hN] at he
  have hi : common q j * N ≤ q := by exact_mod_cast he
  exact Nat.le_of_mul_le_mul_left (hi.trans_eq (common_period q j).symm) (common_pos hq j)

include hq hN in
theorem short_split (hm : 2 * (common q j:ℝ) ≤ scale q N)
    (ht : DivisorCost q t) (h : p ∈ (kept q N B j) ×ˢ (kept q N B j)) :
    ((sliceAt q N B j (level (inverseAt q B j) p)).card:ℝ) ≤
      (1 + 12 * common q j * N / scale q N) * (2*t) +
      if p ∈ exceptional q N B j then (N:ℝ) else 0 := by
  have ht' := ht.1
  have ht₀ : 0 ≤ t := by linarith
  have hw := scale_pos hq hN
  by_cases hp : p ∈ exceptional q N B j
  · rw [ite_eq_left hp]
    exact (Nat.cast_le.mpr (slice_count hq (fits_period hq hN hm) B _)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right hp,add_zero]
  obtain ⟨b,A,C,s⟩ := short_exists hq hN hm B (level (inverseAt q B j) p)
  by_cases ha : A = 0
  · subst A
    exact (hp (s.bad hq (slice_mem.mpr ⟨mem_product.mp h,rfl⟩))).elim
  exact s.nonlinear_count hq ha ht

theorem short_cost {n g w : ℝ} (ht : 0 ≤ t) :
    n^2 * ((1+12*g*n/w)*(2*t)) + t*(n*(1+4*g*n/w))*n ≤
      28*t*n^2*(1+g*n/w) := by
  have h : 0 ≤ t*n^2 := by positivity
  linear_combination 25 * h

include hq hN in
theorem short_energy (hm : 2 * (common q j:ℝ) ≤ scale q N)
    (ht : DivisorCost q t) (B : ℤ) :
    progressionEnergy q N B j ≤
      28*t*(N:ℝ)^2*(1+common q j * (N:ℝ) /scale q N) := by
  have ht' : 0 ≤ t := le_trans zero_le_one ht.1
  have hw := scale_pos hq hN
  refine (energy_split (exceptional q N B j) (t:=(1 + 12 * common q j * N /
    scale q N) * (2*t)) (by positivity) (fun _ hp ↦ short_split hq hN hm ht hp)).trans ?_
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (exceptional_count hq hN ht B j)
    (Nat.cast_nonneg _)) _).trans (short_cost ht')

end
end
end Cubics
