module

public import CubicDivisors.ClassCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact expression for one positive difference and one residue class -/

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

def shifts (P : ℝ) (M : ℕ) := Icc 1 ⌊(M:ℝ)/P⌋₊

theorem mem_shift (hp : 0 < P) :
    i ∈ shifts P M ↔ 1 ≤ i ∧ (i:ℝ)*P ≤ M := by
  rw [shifts,mem_Icc,Nat.le_floor_iff (by positivity),le_div_iff₀ hp]

theorem shift_range (hp : 1 ≤ P) (hi : i ∈ shifts P M) :
    0 < i ∧ i ≤ M ∧ P ≤ M ∧ P ≤ width M i := by
  obtain ⟨hl,hu⟩ := (mem_shift (by linarith : 0 < P)).mp hi
  have he : i ≤ M := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) i) hp).trans hu
  have hp' : P ≤ M := (le_mul_of_one_le_left (by linarith : 0 ≤ P)
    (show 1 ≤ (i:ℝ) by exact_mod_cast hl)).trans hu
  refine ⟨hl,he,hp',?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < i by positivity)
  exact hu.trans (by exact_mod_cast (width_mul hl he).1)

def allowed (P : ℝ) (V c i x y : ℕ) :=
  ∃ p ∈ dyad P, p % V = c ∧ x = y+i*p

theorem allowed_offset (P : ℝ) (V c : ℕ) (hs : s < i) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    allowed P V c i (offset i s u) (offset i s v) ↔ band P V c u v := by
  constructor
  · rintro ⟨p,hp,hc,he⟩
    rw [←offset_add hv] at he
    exact ⟨p,hp,hc,offset_injective hs hu (by omega) he⟩
  rintro ⟨p,hp,hc,rfl⟩
  exact ⟨p,hp,hc,offset_add hv i s p⟩

def goodWeights (q M : ℕ) (B l : ℤ) (V : ℕ) (W : ℕ → ℕ → ℂ) :=
  ∀ c < V, ∀ x ∈ kept q M B l, ‖W c x‖ ≤ 1

variable [NeZero q]

def raw (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) (i c x y : ℕ) :=
  W c x * conj (W c y) * ZMod.stdAddChar
    (a * (i:ZMod q) * (linear q B l x * linear q B l y)⁻¹)

def term (P : ℝ) (V : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ)
    (i c x y : ℕ) := if allowed P V c i x y then raw B l a W i c x y else 0

def classSum (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ)
    (i c s : ℕ) :=
  ∑ x ∈ original q M B l i s, ∑ y ∈ original q M B l i s, term P V B l a W i c x y

theorem term_eq (P : ℝ) (V : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ)
    (c : ℕ) (hs : s < i) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    term P V B l a W i c (offset i s u) (offset i s v) =
      W c (offset i s u) * conj (W c (offset i s v)) *
        mask (band P V c) (kernel (origin B l i s) l i a) u v := by
  by_cases h : band P V c u v
  · rw [term,ite_eq_left ((allowed_offset P V c hs hu hv).mpr h),raw,
      change_origin q B l i s hu,change_origin q B l i s hv,mask,ite_eq_left h,kernel,
      Int.cast_natCast]
  rw [term,ite_eq_right (mt (allowed_offset P V c hs hu hv).mp h),mask,ite_eq_right h,
    mul_zero]

end Exchange

end
end
end Cubics
