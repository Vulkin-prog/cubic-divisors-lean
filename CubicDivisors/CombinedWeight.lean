module

public import CubicDivisors.AreaEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing both the area and rounding terms against the two losses -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {A J w : ℝ}

/-- The rounding term costs at most `2U²`, even when the prescribed
divisor is as large as the index on the entire block. -/
theorem round_price (hu : 1 ≤ 2*U) (hj : 0 < J) (h : w ≤ 2*J) :
    √(w*(U^3/J)) ≤ 2*U^2 := by
  have hp : 0 < U := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 2*J*(U^3/J) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2*U^3 := by field_simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*U^3)]

theorem volume_price (hu : 0 < U) (hj : 0 < J) (hw : 1 ≤ w)
    (ht : T^3 = 2*J) (hb : T ≤ A*U) (ha : 1 ≤ A) :
    √(w*(U^3/J)) * (T^2/w) ≤ 2*A*U^2 := by
  have hw' : 0 < w := by linarith
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = 2*U^3*T/w := by
      have hh : T^4 = 2*J*T := by rw [pow_succ,ht]
      rw [div_pow,← pow_mul]
      change _ * (T^4 / w^2) = _
      rw [hh]
      field_simp
    _ ≤ 2*U^3*(A*U)/1 := by
      apply div_le_div₀ (by positivity) _ (by norm_num) hw
      gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 4*A*U^4),show 0 ≤ A*U^4 by positivity]

theorem charge (hu : 1 ≤ 2*U) (hj : 0 < J) (hw : 1 ≤ w) (h : w ≤ 2*J)
    (hb : J ≤ A*U^3) (ha : 1 ≤ A) :
    let T := (2*J)^(1/3:ℝ)
    (1+T^2/w)*√(w*(U^3/J)) ≤ 6*A*U^2 := by
  intro T
  have hp : 0 < U := by linarith
  have he : T^3 = 2*J := by
    unfold T
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have ht : T ≤ (2*A)*U := by
    apply (pow_le_pow_iff_left₀ (by unfold T;positivity) (by positivity)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [he,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show 2*A ≤ (2*A)^3 by
        nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg A)])
      (by positivity : 0 ≤ U^3)]
  have hx := volume_price hp hj hw he ht (by linarith)
  have hy := round_price hu hj h
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg U)]

end Summation

end
end
end Cubics
