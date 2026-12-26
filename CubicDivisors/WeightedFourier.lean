module

public import CubicDivisors.ReciprocalEnergy
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted additive characters on the full residue ring -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

open scoped ComplexConjugate
variable [NeZero q] {S : Finset ℕ} {u : ℕ → ZMod q} {α β γ : ℕ → ℂ}
def phase (a s x : ZMod q) := ZMod.stdAddChar (a*x*s)

theorem phase_symm (a x y : ZMod q) : phase a x y = phase a y x := by
  rw [phase,phase,mul_right_comm]

theorem phase_add (a s x y : ZMod q) : phase a s (x+y) = phase a s x * phase a s y := by
  rw [phase,phase,phase,mul_add,add_mul,AddChar.map_add_eq_mul]

theorem phase_sub (a s x y : ZMod q) :
    phase a s (x-y) = phase a s x * conj (phase a s y) := by
  rw [phase,phase,phase,mul_sub,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]

theorem phase_sum (ha : IsUnit a) (x y : ZMod q) :
    (∑ s : ZMod q, phase a s (x-y)) = if y = x then (q:ℂ) else 0 := by
  by_cases h : y = x
  · subst y
    simp [phase,ZMod.card]
  rw [ite_eq_right h]
  have hn : a*(x-y) ≠ 0 := fun h' ↦ h (sub_eq_zero.mp (ha.mul_right_eq_zero.mp h')).symm
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hn)

def wave {ι : Type*} (T : Finset ι) (v : ι → ZMod q) (γ : ι → ℂ)
    (a s : ZMod q) : ℂ := ∑ x ∈ T, γ x * phase a s (v x)

def prodWeight {ι : Type*} (γ : ι → ℂ) (p : ι × ι) : ℂ := γ p.1 * γ p.2

theorem wave_square (S : Finset ℕ) (u : ℕ → ZMod q) (γ : ℕ → ℂ) (a s : ZMod q) :
    wave S u γ a s ^ 2 = wave (S ×ˢ S) (level u) (prodWeight γ) a s := by
  rw [sq,wave,wave,sum_mul_sum,sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [level,prodWeight,phase_add]
  ring

theorem prod_bound {ι : Type*} {T : Finset ι} {γ : ι → ℂ}
    (h : ∀ i ∈ T, ‖γ i‖ ≤ 1) : ∀ p ∈ T ×ˢ T, ‖prodWeight γ p‖ ≤ 1 := by
  intro p hp
  rw [prodWeight,norm_mul]
  exact (mul_le_mul (h _ (mem_product.mp hp).1) (h _ (mem_product.mp hp).2)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end
end Cubics
