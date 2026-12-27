module

public import CubicDivisors.ExponentialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform absorption of both logarithmic losses -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

theorem bit_bound (hh : 2 ≤ H) : (bits H:ℝ) ≤ (1+1/log 2)*(1+6*log H) := by
  have hh' : 1 ≤ H := by linarith
  have he : 4*(↑⌈H^3⌉₊:ℝ) ≤ H^6 := by
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ H^3)
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 3
    rw [show H^6 = (H^3)^2 by ring]
    nlinarith
  refine (Exchange.digits_log (one_le_pow₀ hh') he).trans ?_
  rw [Real.log_pow]
  push_cast
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn := Real.log_nonneg hh'
  rw [div_eq_mul_inv,one_div]
  linarith [inv_pos.mpr ht]

def logFee := 1 + 12*(1+1/log 2)*gaussianRate

theorem logFee_one : 1 ≤ logFee := by
  have := gaussianRate_nonneg
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact le_add_of_nonneg_right (by positivity)

theorem fee_log (hh : 2 ≤ H) : fee H ≤ logFee*(1+log H) := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ := Real.log_nonneg (by linarith : 1 ≤ H)
  have he := gaussianRate_nonneg
  have hp : 0 ≤ (1+1/log 2)*gaussianRate := by positivity
  unfold fee logFee
  linarith only [mul_le_mul_of_nonneg_right (bit_bound hh) he,hp,h₀]

theorem fee_price (hh : 2 ≤ H) (hε : 0 < ε) :
    fee H * H^(ε/3) * (1+log H) ≤
      logFee*(1+1/(ε/3))^2 * H^ε := by
  have hδ : 0 < ε/3 := by positivity
  have he := log_cost hδ (by linarith : 1 ≤ H) le_rfl
  have hl := log_nonneg (by linarith : 1 ≤ H)
  have hu := logFee_one
  calc
    _ ≤ logFee*(1+log H) * H^(ε/3) * (1+log H) := by gcongr;exact fee_log hh
    _ ≤ logFee*((1+1/(ε/3))*H^(ε/3)) * H^(ε/3) * ((1+1/(ε/3))*H^(ε/3)) := by gcongr
    _ = logFee*(1+1/(ε/3))^2 * (H^(ε/3))^3 := by ring
    _ = _ := by
      rw [← rpow_mul_natCast (by positivity : 0 ≤ H),
        show ε/3*↑(3:ℕ) = ε by push_cast;ring]

end Interval

end
end
end Cubics
