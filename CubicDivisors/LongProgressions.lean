module

public import CubicDivisors.ExceptionalCount
public import CubicDivisors.ReciprocalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy from the exact period, including intervals longer than the modulus -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

include hq in
theorem equal_gap (hy : y ∈ kept q N B j) (hz : z ∈ kept q N B j)
    (he : inverseAt q B j y = inverseAt q B j z) (hne : y ≠ z) :
    (period q j:ℝ) ≤ |(y:ℝ)-z| := by
  have hh : linear q B j y = linear q B j z := by
    have hu := ZMod.inv_mul_of_unit _ (kept_mem.mp hy).2
    have hv := ZMod.inv_mul_of_unit _ (kept_mem.mp hz).2
    rw [inverseAt,inverseAt] at he
    rw [←he] at hv
    linear_combination linear q B j z * hu - linear q B j y * hv
  have hd : (period q j:ℤ) ∣ (y:ℤ)-z := by
    rw [←period_cancel hq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    unfold linear at hh
    linear_combination hh
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero] at hd
  simpa only [Int.cast_natCast] using apart hd (by omega)

include hq in
theorem long_slice (B : ℤ) (l : ZMod q) :
    ((sliceAt q N B j l).card:ℝ) ≤ N * (1 + (N:ℝ)/period q j) := by
  have hp := period_pos hq j
  refine le_trans (row_count (kept q N B j) _ (fun x y ↦
    inverseAt q B j x + inverseAt q B j y = l)
    (fun p h ↦ slice_mem.mp h) (t:=1 + (N:ℝ)/period q j) ?_) ?_
  · intro x _
    apply separated_count _ (fun y : ℕ ↦ (y:ℝ)) (a:=0) (by positivity) (by positivity)
    · intro y hy
      rw [zero_add]
      exact ⟨by positivity,by exact_mod_cast (kept_mem.mp (mem_filter.mp hy).1).1.2⟩
    intro y hy z hz
    obtain ⟨hy',e⟩ := mem_filter.mp hy
    obtain ⟨hz',e'⟩ := mem_filter.mp hz
    exact equal_gap hq hy' hz' (add_left_cancel (e.trans e'.symm))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast kept_count ..) (by positivity)

include hq in
theorem long_energy (N : ℕ) (B j : ℤ) :
    progressionEnergy q N B j ≤ (N:ℝ)^3 * (1 + common q j * (N:ℝ)/q) := by
  have hg := common_pos hq j
  have hp := period_pos hq j
  have hd : (N:ℝ)/period q j = common q j * (N:ℝ)/q := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have h : (common q j:ℝ) * period q j = q := by exact_mod_cast common_period q j
    linear_combination -(N:ℝ)*h
  rw [←hd,progression_sum]
  refine (sum_le_sum (fun p _ ↦ long_slice (j:=j) hq (N:=N) B
    (level (inverseAt q B j) p))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (kept_square ..) (by positivity)).trans_eq (by ring)

end
end
end Cubics
