module

public import CubicDivisors.PositiveShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A compatible reciprocal phase on every nonempty residue class -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Exchange

variable {q : ℕ} {a : ZMod q}

variable {s i p e V c x y r z M u v : ℕ} {l B : ℤ} {P H H₁ K C δ R ε : ℝ}
variable {W : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℂ}
open scoped ComplexConjugate

theorem delta_mul (h : x%p = y%p) : delta p x y * p = (x:ℤ)-y :=
  Int.ediv_mul_cancel (Nat.modEq_iff_dvd.mp h.symm)

theorem delta_sub (hp : 0 < p) (h : x%p = y%p) (ht : x%p = z%p) :
    delta p x z - delta p y z = delta p x y := by
  apply mul_right_cancel₀ (show (p:ℤ) ≠ 0 by positivity)
  rw [sub_mul,delta_mul ht,delta_mul (h.symm.trans ht),delta_mul h]
  ring

theorem delta_linear (q : ℕ) (B l : ℤ) (h : x%p = y%p) :
    linear q B l x - linear q B l y = l*(delta p x y:ZMod q)*(p:ZMod q) := by
  have he := congrArg (Int.cast : ℤ → ZMod q) (delta_mul h)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast] at he
  unfold linear
  linear_combination -(l:ZMod q)*he

theorem delta_relation (q : ℕ) (B l : ℤ) (hp : 0 < p)
    (h : x%p = y%p) (ht : x%p = z%p) :
    (delta p x z:ZMod q) * linear q B l y - (delta p y z:ZMod q) * linear q B l x =
      (delta p x y:ZMod q) * linear q B l z := by
  have he := congrArg (Int.cast : ℤ → ZMod q) (delta_sub hp h ht)
  rw [Int.cast_sub] at he
  have hx := delta_linear q B l ht
  have hy := delta_linear q B l (h.symm.trans ht)
  linear_combination linear q B l z * he + (delta p x z:ZMod q)*hy -
    (delta p y z:ZMod q)*hx

def quotient (q : ℕ) (B l : ℤ) (p x y : ℕ) :=
  (delta p x y:ZMod q) * inverseAt q B l x * inverseAt q B l y

theorem quotient_sub (hp : 0 < p) (h : x%p = y%p) (ht : x%p = z%p)
    (hx : x ∈ kept q M B l) (hy : y ∈ kept q M B l) (hz : z ∈ kept q M B l) :
    quotient q B l p x z - quotient q B l p y z = quotient q B l p x y := by
  have e := delta_relation q B l hp h ht
  have e₁ := ZMod.inv_mul_of_unit _ (kept_mem.mp hx).2
  have e₂ := ZMod.inv_mul_of_unit _ (kept_mem.mp hy).2
  have e₃ := ZMod.inv_mul_of_unit _ (kept_mem.mp hz).2
  let X := inverseAt q B l x
  let Y := inverseAt q B l y
  let Z := inverseAt q B l z
  change X * linear q B l x = 1 at e₁
  change Y * linear q B l y = 1 at e₂
  change Z * linear q B l z = 1 at e₃
  change (delta p x z:ZMod q)*X*Z - (delta p y z:ZMod q)*Y*Z = (delta p x y:ZMod q)*X*Y
  linear_combination X*Y*Z*e - (delta p x z:ZMod q)*X*Z*e₂ +
    (delta p y z:ZMod q)*Y*Z*e₁ + (delta p x y:ZMod q)*X*Y*e₃

theorem inverse_product {A D : ZMod q} (hA : IsUnit A) (hD : IsUnit D) :
    (A*D)⁻¹ = A⁻¹*D⁻¹ := by
  apply (hA.mul hD).mul_right_cancel
  rw [ZMod.inv_mul_of_unit _ (hA.mul hD),
    show A⁻¹*D⁻¹*(A*D) = A⁻¹*A*(D⁻¹*D) by ring,
    ZMod.inv_mul_of_unit _ hA,ZMod.inv_mul_of_unit _ hD,one_mul]

end Exchange

end
end
end Cubics
