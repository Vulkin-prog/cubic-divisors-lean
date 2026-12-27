module

public import CubicDivisors.CentredModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The single jump in one period of the fractional part -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

theorem grid_fract (hn : 0 < n) (a : ℤ) :
    Int.fract ((a:ℝ)/n) = ((a%(n:ℤ):ℤ):ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hn'' : 0 < (n:ℤ) := by positivity
  have h : (a:ℝ)/n = ((a%(n:ℤ):ℤ):ℝ)/n + ((a/(n:ℤ):ℤ):ℝ) := by
    have hh := congrArg (Int.cast (R:=ℝ)) (Int.emod_add_mul_ediv a n)
    push_cast at hh
    field_simp
    linarith
  rw [h,Int.fract_add_intCast]
  apply Int.fract_eq_self.mpr
  rw [div_lt_one hn']
  exact ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg a hn''.ne') hn'.le,
    by exact_mod_cast Int.emod_lt_of_pos a hn''⟩

theorem jump_mod (hn : 0 < n) (a : ℤ) :
    (a+1)%(n:ℤ) - a%(n:ℤ) = 1 - (if (n:ℤ) ∣ a+1 then (n:ℤ) else 0) := by
  have h₀ : (0:ℤ) < n := by positivity
  have h₁ := Int.emod_nonneg a h₀.ne'
  have h₂ := Int.emod_lt_of_pos a h₀
  rw [← Int.emod_add_emod]
  by_cases h : a%(n:ℤ)+1 = n
  · have hu : (n:ℤ) ∣ a+1 :=
      Int.dvd_of_emod_eq_zero (by rw [← Int.emod_add_emod,h,Int.emod_self])
    rw [ite_eq_left hu,h,Int.emod_self];omega
  · have ht := Int.emod_eq_of_lt (by omega : 0 ≤ a%(n:ℤ)+1)
      (by omega : a%(n:ℤ)+1 < n)
    have hu : ¬ (n:ℤ) ∣ a+1 := by
      intro he
      have hv := Int.emod_eq_zero_of_dvd he
      rw [← Int.emod_add_emod,ht] at hv
      omega
    rw [ht,ite_eq_right hu];omega

theorem jump_fract (hn : 0 < n) (a : ℤ) :
    (n:ℂ) * (Complex.ofReal (Int.fract (((a+1:ℤ):ℝ)/n)) - Complex.ofReal (Int.fract ((a:ℝ)/n))) =
      1 - (if (n:ℤ) ∣ a+1 then (n:ℂ) else 0) := by
  rw [grid_fract hn,grid_fract hn]
  push_cast
  have he := congrArg (Int.cast (R:=ℂ)) (jump_mod hn a)
  simp only [Int.cast_sub,Int.cast_one,apply_ite Int.cast,Int.cast_natCast,Int.cast_zero] at he
  rw [← sub_div,mul_div_cancel₀ _ (by positivity : (n:ℂ) ≠ 0)]
  exact he

end Interval

end
end
end Cubics
