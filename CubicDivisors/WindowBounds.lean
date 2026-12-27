module

public import CubicDivisors.WindowFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided inequalities valid even at discontinuities -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

theorem round_le (r : ℕ) (x : ℝ) : (rounded r x:ℝ) ≤ x * mesh r := Int.floor_le _

theorem round_lt (r : ℕ) (x : ℝ) : x * mesh r < (rounded r x:ℝ) + 1 :=
  Int.lt_floor_add_one _

theorem round_error (r : ℕ) (x : ℝ) : |gridPoint r x-x| ≤ 1 / mesh r := by
  have hn := mesh_pos r
  have hn' : 0 < (mesh r:ℝ) := by positivity
  rw [gridPoint,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn').mpr (round_le r x))),
    neg_sub,sub_div' hn'.ne',div_le_div_iff_of_pos_right hn']
  linarith [round_lt r x]

theorem forward (hj : 0 < j) (r : ℕ) (x : ℝ) :
    average r j 1 x ≤ centre r x + j/mesh r := by
  have hn := mesh_pos r
  have hn' : 0 < (mesh r:ℝ) := by positivity
  rw [average_eq,div_le_iff₀ (by positivity : 0 < (j:ℝ))]
  refine (sum_le_sum (g:=fun _ => centre r x + j/mesh r) ?_).trans_eq ?_
  · intro i hi
    have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from mem_range.mp hi)
    rw [Int.cast_one]
    refine (centre_increase r ((le_div_iff₀ hn').mpr ?_)).trans (by
      gcongr
      rw [div_sub' hn'.ne',div_le_div_iff_of_pos_right hn']
      linarith [round_le r x])
    linarith [round_lt r x,show (0:ℝ) ≤ i by positivity]
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem backward (hj : 0 < j) (r : ℕ) (x : ℝ) :
    centre r x - j/mesh r ≤ average r j (1-j) x := by
  have hn := mesh_pos r
  have hn' : 0 < (mesh r:ℝ) := by positivity
  rw [average_eq,le_div_iff₀ (by positivity : 0 < (j:ℝ))]
  refine le_trans (b:=∑ _ ∈ range j, (centre r x - j/mesh r)) (by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]) (sum_le_sum ?_)
  intro i hi
  have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from mem_range.mp hi)
  rw [Int.cast_sub,Int.cast_one,Int.cast_natCast,sub_le_iff_le_add]
  refine (centre_increase r ((div_le_iff₀ hn').mpr ?_)).trans (by
    gcongr
    rw [sub_div' hn'.ne',div_le_div_iff_of_pos_right hn']
    linarith [round_lt r x,show (0:ℝ) ≤ i by positivity])
  linarith [round_le r x]

end Interval

end
end
end Cubics
