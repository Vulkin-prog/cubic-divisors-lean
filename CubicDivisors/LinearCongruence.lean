module

public import CubicDivisors.ShortEquation
public import CubicDivisors.SeparatedFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two retained pairs sharing the first coordinate are separated by half the modulus -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

def opposite (r : ℕ) (B j : ℤ) (x y : ℕ) :=
  linear r B j x + linear r B j y = 0

theorem doubles (hx : IsUnit (linear r B j x))
    (h : opposite r B j x y) (h' : opposite r B j x z) :
    (2:ZMod r) * y = 2 * z := by
  apply sub_eq_zero.mp
  apply hx.mul_left_eq_zero.mp
  unfold opposite at h h'
  unfold linear at *
  linear_combination ((x:ZMod r)-z)*h + ((y:ZMod r)-x)*h'

theorem unit_down (hr : r ∣ q) (hx : x ∈ kept q N B j) : IsUnit (linear r B j x) := by
  have he := (kept_mem.mp hx).2.map (ZMod.castHom hr (ZMod r))
  simpa only [linear,map_add,map_mul,map_intCast,map_natCast] using he

theorem opposite_gap (hr : r ∣ q) (hx : x ∈ kept q N B j)
    (h : opposite r B j x y) (h' : opposite r B j x z) (hne : y ≠ z) :
    (r:ℝ) / 2 ≤ |(y:ℝ)-z| := by
  have h₀ : (((2:ℤ)*y:ℤ):ZMod r) = (((2:ℤ)*z:ℤ):ZMod r) := by
    push_cast
    exact doubles (unit_down hr hx) h h'
  have he := apart h₀ (by omega)
  push_cast at he
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem opposite_count (hr : r ∣ q) (hr' : 0 < r) (hx : x ∈ kept q N B j) :
    (((kept q N B j).filter (opposite r B j x)).card:ℝ) ≤ 1 + 2*N/(r:ℝ) := by
  have hb (y) (hy : y ∈ (kept q N B j).filter (opposite r B j x)) :
      (0:ℝ) ≤ y ∧ (y:ℝ) ≤ 0 + N := by
    rw [zero_add]
    exact ⟨by positivity,by exact_mod_cast (kept_mem.mp (mem_filter.mp hy).1).1.2⟩
  refine le_trans (separated_count _ (fun y : ℕ ↦ (y:ℝ)) (by positivity)
    (show (0:ℝ) < (r:ℝ)/2 by positivity) hb ?_) ?_
  · intro y hy z hz
    exact opposite_gap hr hx (mem_filter.mp hy).2 (mem_filter.mp hz).2
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

end
end
end Cubics
