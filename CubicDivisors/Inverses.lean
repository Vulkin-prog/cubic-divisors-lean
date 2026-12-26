module

public import CubicDivisors.SupportPart
public import CubicDivisors.UniformPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral inverses and their reductions at nonprime moduli -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {x y z a b A D T K h k U : ℤ} {m n p q V w v : ℕ}

/-- A fixed inverse whenever the argument is a unit. -/
def invAt (n : ℕ) (x : ℤ) := x.gcdA n

theorem inv_eq (h : IsCoprime x (n:ℤ)) : x * invAt n x ≡ 1 [ZMOD (n:ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  use x.gcdB n
  have he := Int.gcd_eq_gcd_ab x n
  rw [Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one] at he
  exact sub_eq_of_eq_add' he

theorem unit_cast (h : IsCoprime x (n:ℤ)) : IsUnit (x : ZMod n) := by
  have he := (ZMod.intCast_eq_intCast_iff ..).mpr (inv_eq h)
  rw [Int.cast_mul,Int.cast_one] at he
  exact IsUnit.of_mul_eq_one _ he

theorem inv_cast (h : IsCoprime x (n:ℤ)) : (invAt n x : ZMod n) = (x : ZMod n)⁻¹ := by
  apply (unit_cast h).mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ (unit_cast h),← Int.cast_mul,← Int.cast_one (R:=ZMod n)]
  exact (ZMod.intCast_eq_intCast_iff ..).mpr (inv_eq h)

theorem inv_reduce (hd : m ∣ n) (h : IsCoprime x (n:ℤ)) :
    (invAt n x : ZMod m) = (x : ZMod m)⁻¹ := by
  have h' := unit_cast (h.of_isCoprime_of_dvd_right
    (by exact_mod_cast hd : (m:ℤ) ∣ n))
  apply h'.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ h',← Int.cast_mul,← Int.cast_one (R:=ZMod m)]
  exact (ZMod.intCast_eq_intCast_iff ..).mpr ((inv_eq h).of_dvd (by exact_mod_cast hd))

theorem natAbs_coprime : IsCoprime x (n:ℤ) ↔ x.natAbs.Coprime n := by
  rw [Int.isCoprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast]

theorem lift_unit (hw : On w n) (h : IsCoprime x (n:ℤ)) :
    IsCoprime x ((n*w:ℕ):ℤ) := by
  rw [natAbs_coprime] at *
  exact h.mul_right (hw.coprime h)

end Lattice

end
end
end Cubics
