module

public import CubicDivisors.TwoCharacters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary estimates on a circle -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

theorem chord (hx : |x| ≤ 1/2) : |x| ≤ ‖wave x - 1‖ := by
  have hs := le_sin_mul (by positivity : 0 ≤ 2*|x|) (by linarith)
  rw [show π/2*(2*|x|) = π*|x| by ring,← abs_of_nonneg pi_pos.le,← abs_mul] at hs
  rw [wave,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*x/2 = π*x by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : sin |π*x| ≤ |sin (π*x)| := by
    rcases le_total 0 (π*x) with h|h
    · rw [abs_of_nonneg h];exact le_abs_self _
    · rw [abs_of_nonpos h,sin_neg];exact neg_le_abs _
  linarith [abs_nonneg x]

theorem wave_lipschitz (x y : ℝ) : ‖wave x - wave y‖ ≤ 8*|x-y| := by
  have hid : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [hid,norm_mul,wave_norm,mul_one,wave,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

theorem ec_one (hn : 0 < n) (a : ℤ) : ec n a = 1 ↔ (n:ℤ) ∣ a := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [ec_std,← (ZMod.stdAddChar (N:=n)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ec_diff (n : ℕ) (h a : ℤ) :
    ec n (h*(a+1))-ec n (h*a) = ec n (h*a) * (ec n h - 1) := by
  rw [mul_add,mul_one,ec_add,mul_sub,mul_one]

theorem ec_geom (n j : ℕ) (h a : ℤ) :
    (∑ i ∈ range j, ec n (h*((i:ℤ)+a))) * (ec n h - 1) =
    ec n (h*((j:ℤ)+a)) - ec n (h*a) := by
  rw [sum_mul]
  have hs := sum_range_sub (fun i => ec n (h*((i:ℤ)+a))) j
  simp only [Nat.cast_zero,zero_add] at hs
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hs
  rw [← ec_diff,Nat.cast_succ,add_right_comm]

end Interval

end
end
end Cubics
