module

public import CubicDivisors.ResidueCocycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adjoining nonunit outer moduli before Cauchy–Schwarz -/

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

def anchor (S : Finset ℕ) (p r : ℕ) :=
  if h : ∃ t ∈ S, t%p = r then h.choose else 0

theorem anchor_mem {S : Finset ℕ} (p : ℕ) (hx : x ∈ S) :
    anchor S p (x%p) ∈ S ∧ x%p = anchor S p (x%p) % p := by
  have he : ∃ t ∈ S, t%p = x%p := ⟨_,hx,rfl⟩
  rw [anchor,dite_eq_left he]
  exact ⟨he.choose_spec.1,he.choose_spec.2.symm⟩

def potential (M : ℕ) (B l : ℤ) (a : ZMod q) (p x : ℕ) : ZMod q :=
  if IsUnit (p:ZMod q) then a*((p:ZMod q) * linear q B l x)⁻¹
  else -a*l * quotient q B l p x (anchor (kept q M B l) p (x%p))

theorem potential_sub (a : ZMod q) (hp : 0 < p) (h : x%p = y%p)
    (hx : x ∈ kept q M B l) (hy : y ∈ kept q M B l) :
    potential M B l a p x - potential M B l a p y =
      (-a*l) * quotient q B l p x y := by
  unfold potential
  by_cases hu : IsUnit (p:ZMod q)
  · have he := congrArg (Int.cast : ℤ → ZMod q) (delta_mul h).symm
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
      mul_comm (delta p x y:ZMod q)] at he
    have ux := (kept_mem.mp hx).2
    have uy := (kept_mem.mp hy).2
    have ee := exchange _ _ _ _ a (B:ZMod q) (l:ZMod q) _ _ _ he
      (ZMod.inv_mul_of_unit _ ux) (ZMod.inv_mul_of_unit _ uy) (ZMod.inv_mul_of_unit _ hu)
    rw [ite_eq_left hu,ite_eq_left hu,inverse_product hu ux,inverse_product hu uy,
      ←mul_assoc,←mul_assoc a,quotient,inverseAt,inverseAt]
    unfold linear at *
    linear_combination ee
  obtain ⟨hz,ht⟩ := anchor_mem p hx
  rw [ite_eq_right hu,ite_eq_right hu,←h,←mul_sub,quotient_sub hp h ht hx hy hz]

variable [NeZero q]

def rows (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) (p x : ℕ) :=
  W (p%V) x * ZMod.stdAddChar (potential M B l a p x)

theorem rows_bounded (a : ZMod q) (hV : 0 < V) (hw : goodWeights q M B l V W)
    (p : ℕ) (hx : x ∈ kept q M B l) : ‖rows V M B l a W p x‖ ≤ 1 := by
  rw [rows,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact hw _ (Nat.mod_lt p hV) _ hx

theorem rows_pair (V : ℕ) (a : ZMod q) (W : ℕ → ℕ → ℂ)
    (hp : 0 < p) (h : x%p = y%p) (hx : x ∈ kept q M B l) (hy : y ∈ kept q M B l) :
    rows V M B l a W p x * conj (rows V M B l a W p y) =
      entry V B l (-a*(l:ZMod q)) W p x y := by
  rw [rows,rows,map_mul,entry,inverse_product (kept_mem.mp hx).2 (kept_mem.mp hy).2,
    mul_mul_mul_comm,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,←sub_eq_add_neg,
    potential_sub a hp h hx hy,quotient,inverseAt,inverseAt]
  congr 2
  ring

end Exchange

end
end
end Cubics
