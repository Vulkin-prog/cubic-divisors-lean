module

public import CubicDivisors.GridJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite expansion of the fractional part up to a common constant -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

def coeff (r : ℕ) (h : ℤ) := -ec (mesh r) h / ((mesh r:ℂ) * (ec (mesh r) h - 1))

theorem denom (hh : h ∈ modes r) :
    0 < ‖ec (mesh r) h - 1‖ := by
  have ht := mode_pos hh
  have hn := mesh_pos r
  exact lt_of_lt_of_le (by positivity) (mode_chord hh)

theorem coeff_bound (hh : h ∈ modes r) : ‖coeff r h‖ ≤ 1 / |(h:ℝ)| := by
  have hn := mesh_pos r
  have ht := mode_pos hh
  rw [coeff,norm_div,norm_neg,norm_ec,norm_mul,Complex.norm_natCast]
  exact one_div_le_one_div_of_le ht ((div_le_iff₀' (by positivity : 0 < (mesh r:ℝ))).mp
    (mode_chord hh))

def series (r : ℕ) (a : ℤ) := ∑ h ∈ modes r, coeff r h * ec (mesh r) (h*a)

theorem mode_diff (hh : h ∈ modes r) (a : ℤ) :
    (mesh r:ℂ) * (coeff r h * ec (mesh r) (h*(a+1)) - coeff r h * ec (mesh r) (h*a)) =
      -ec (mesh r) (h*(a+1)) := by
  have ht := norm_pos_iff.mp (denom hh)
  have hn := mesh_pos r
  rw [← mul_sub,ec_diff,coeff,mul_add,mul_one,ec_add]
  field_simp

def residual (r : ℕ) (a : ℤ) :=
  Complex.ofReal (Int.fract ((a:ℝ)/mesh r)) - series r a

theorem residual_add (r : ℕ) (a : ℤ) : residual r (a+1) = residual r a := by
  have hn := mesh_pos r
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show (mesh r:ℂ) ≠ 0 by positivity)
  rw [mul_zero,residual,residual,sub_sub_sub_comm,mul_sub,jump_fract hn,series,series,
    ← sum_sub_distrib,mul_sum]
  rw [sum_congr rfl (g:=fun h => -ec (mesh r) (h*(a+1))) (fun _ hh => mode_diff hh a),
    sum_neg_distrib,orthogonal]
  ring

theorem grid_series (r : ℕ) (a : ℤ) :
    Complex.ofReal (Int.fract ((a:ℝ)/mesh r)) = series r a + residual r 0 := by
  have he : residual r a = residual r 0 := by
    refine Int.induction_on a rfl (fun i hi => (residual_add r i).trans hi) ?_
    intro i hi
    have hu := residual_add r (-(i:ℤ)-1)
    rw [sub_add_cancel] at hu
    exact hu.symm.trans hi
  rw [← he,residual,add_sub_cancel]

end Interval

end
end
end Cubics
