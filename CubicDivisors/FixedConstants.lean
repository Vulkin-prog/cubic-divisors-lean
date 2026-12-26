module

public import CubicDivisors.FullRoots
public import CubicDivisors.RepresentativeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One constant for all size bounds attached to the original cubic -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

structure Constant (F : ℤ[X]) (A : ℝ) : Prop where
  large : 6 ≤ A
  a : ((lead F).natAbs:ℝ) ≤ A
  index : idxPrice (quad F) (lin F) (const F) ≤ A
  norm : normPrice (quad F) (lin F) (const F) ≤ A
  cramer : cramerPrice (quad F) (lin F) (const F) ≤ A

theorem constant_exists (F : ℤ[X]) : ∃ A : ℝ, Constant F A := by
  refine ⟨max 6 (max ((lead F).natAbs:ℝ) (max (idxPrice (quad F) (lin F) (const F))
    (max (normPrice (quad F) (lin F) (const F))
      (cramerPrice (quad F) (lin F) (const F))))),?_⟩
  constructor <;> simp only [le_max_iff] <;> simp

variable {A : ℝ}

theorem Constant.one (hc : Constant F A) : 1 ≤ A := le_trans (by norm_num) hc.large

theorem Context.high (hc : Context F H P h) : 1 ≤ H := le_trans (by norm_num) hc.large

theorem Context.pos (hc : Context F H P h) : 0 < P := lt_of_lt_of_le zero_lt_one hc.medium

theorem Context.H_pos (hc : Context F H P h) : 0 < H := hc.pos.trans_le hc.le

theorem Context.freq4 (hc : Context F H P h) : (h.natAbs:ℝ) ≤ H^4 := by
  have hh := hc.H_pos
  rw [cast_magnitude,pow_succ]
  exact hc.freq.trans (mul_le_mul_of_nonneg_left hc.le (by positivity))

def scaleTop (A H : ℝ) := A^4 * H^7

theorem scaleTop_large (ha : 6 ≤ A) (hh : 1 ≤ H) : 2*H ≤ scaleTop A H := by
  simpa only [scaleTop] using mul_le_mul
    (le_trans (show 2 ≤ A by linarith)
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 1 ≤ (4:ℕ))))
    (by simpa using pow_le_pow_right₀ hh (by decide : 1 ≤ (7:ℕ)) : H ≤ H^7)
    (by positivity) (by positivity)

theorem scaleTop_cubic (ha : 6 ≤ A) (hh : 1 ≤ H) : A*H^3 ≤ scaleTop A H := by
  have he : 1 ≤ A := by linarith
  exact mul_le_mul (by simpa using pow_le_pow_right₀ he (by decide : 1 ≤ (4:ℕ)))
    (pow_le_pow_right₀ hh (by decide : 3 ≤ (7:ℕ))) (by positivity) (by positivity)

theorem scaleTop_product (ha : 6 ≤ A) (hh : 1 ≤ H) :
    2*H^3*(2*H) ≤ scaleTop A H := by
  rw [show 2*H^3*(2*H) = 4*H^4 by ring]
  exact mul_le_mul (le_trans (show 4 ≤ A by linarith)
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 1 ≤ (4:ℕ))))
    (pow_le_pow_right₀ hh (by decide : 4 ≤ (7:ℕ))) (by positivity) (by positivity)

end Expansion

end
end
end Cubics
