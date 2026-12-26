module

public import CubicDivisors.Inverses
public import CubicDivisors.ComplexChirp
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chinese remaindering of phases, with a modulus-one convention -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {x y z a b A D T K h k U : ℤ} {m n p q V w v : ℕ}

open Separation

def ec (n : ℕ) (x : ℤ) := wave (x/(n:ℝ))

theorem wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

@[simp] theorem norm_ec (n : ℕ) (x : ℤ) : ‖ec n x‖ = 1 := by
  rw [ec,wave,Complex.norm_exp]
  simp

theorem ec_std [NeZero n] (x : ℤ) : ec n x = ZMod.stdAddChar (x:ZMod n) := by
  rw [ZMod.stdAddChar_coe,ec,wave]
  push_cast
  congr 1
  ring

theorem ec_congr (hn : 0 < n) (h : x ≡ y [ZMOD (n:ℤ)]) : ec n x = ec n y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [ec_std,ec_std,(ZMod.intCast_eq_intCast_iff ..).mpr h]

theorem ec_add (n : ℕ) (x y : ℤ) : ec n (x+y) = ec n x * ec n y := by
  rw [ec,Int.cast_add,add_div,wave_add]
  rfl

theorem ec_pull (hn : 0 < n) (m : ℕ) (x : ℤ) :
    ec (n*m) (n*x) = ec m x := by
  unfold ec
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_div_mul_left _ _
    (show (n:ℝ) ≠ 0 by positivity)]

theorem crt_sum (h : n.Coprime p) (x : ℤ) :
    x ≡ (p:ℤ)*(x*invAt n p) + (n:ℤ)*(x*invAt p n) [ZMOD ((n*p:ℕ):ℤ)] := by
  rw [Int.modEq_iff_dvd,Nat.cast_mul]
  apply (Nat.isCoprime_iff_coprime.mpr h).mul_dvd
  · have hi := inv_eq (Nat.isCoprime_iff_coprime.mpr h.symm)
    rw [add_sub_right_comm,mul_left_comm (p:ℤ) x]
    exact dvd_add (Int.modEq_iff_dvd.mp (by simpa using (hi.symm.mul_left x))) (dvd_mul_right ..)
  · have hi := inv_eq (Nat.isCoprime_iff_coprime.mpr h)
    rw [add_sub_assoc,mul_left_comm (n:ℤ) x]
    exact dvd_add (dvd_mul_right ..) (Int.modEq_iff_dvd.mp (by simpa using (hi.symm.mul_left x)))

theorem ec_split (hn : 0 < n) (hp : 0 < p) (hc : n.Coprime p) (x : ℤ) :
    ec (n*p) x = ec n (x*invAt n p) * ec p (x*invAt p n) := by
  rw [ec_congr (Nat.mul_pos hn hp) (crt_sum hc x),ec_add,ec_pull hn,
    Nat.mul_comm n p,ec_pull hp]

end Lattice

end
end
end Cubics
