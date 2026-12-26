module

public import CubicDivisors.OrderMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive integer coordinates for a subprogression -/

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

def width (M i : ℕ) := (M-1)/i+1

def offset (i s u : ℕ) := s+1+i*(u-1)

def coord (i x : ℕ) := (x-1)/i+1

def label (i x : ℕ) := (x-1)%i

def origin (B l : ℤ) (i s : ℕ) := B+l*((s:ℤ)+1-i)

theorem restore (i : ℕ) (hx : 1 ≤ x) : offset i (label i x) (coord i x) = x := by
  simp only [offset,label,coord,Nat.add_sub_cancel]
  have := Nat.mod_add_div (x-1) i
  omega

theorem unoffset (hs : s < i) (hu : 1 ≤ u) :
    label i (offset i s u) = s ∧ coord i (offset i s u) = u := by
  have he : offset i s u - 1 = s+i*(u-1) := by unfold offset; omega
  unfold label coord
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,Nat.add_mul_div_left _ _
    (by omega),Nat.div_eq_of_lt hs]
  omega

theorem offset_pos (i s u : ℕ) : 1 ≤ offset i s u := by unfold offset;omega

theorem offset_add (hv : 1 ≤ v) (i s p : ℕ) :
    offset i s (v+p) = offset i s v + i*p := by
  rw [offset,offset,show v+p-1 = v-1+p by omega,mul_add,←add_assoc]

theorem offset_injective (hs : s < i) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : offset i s u = offset i s v) : u = v := by
  rw [←(unoffset hs hu).2,h,(unoffset hs hv).2]

theorem label_add (hy : 1 ≤ y) (i p : ℕ) : label i (y+i*p) = label i y := by
  rw [label,label,show y+i*p-1 = y-1+i*p by omega,Nat.add_mul_mod_self_left]

theorem width_le (hM : 1 ≤ M) (i : ℕ) : width M i ≤ M := by
  unfold width
  have := Nat.div_le_self (M-1) i
  omega

theorem width_mul (hi : 0 < i) (h : i ≤ M) :
    M ≤ i*width M i ∧ i*width M i ≤ 2*M := by
  rw [width,mul_add,mul_one]
  have := Nat.div_add_mod (M-1) i
  have := Nat.mod_lt (M-1) hi
  omega

theorem width_cast (h : x ≤ M) (i : ℕ) : coord i x ≤ width M i :=
  Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right h _)) _

theorem change_origin (q : ℕ) (B l : ℤ) (i s : ℕ) (hu : 1 ≤ u) :
    linear q B l (offset i s u) = linear q (origin B l i s) (l*i) u := by
  unfold linear origin offset
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hu]
  push_cast
  ring

end Exchange

end
end
end Cubics
