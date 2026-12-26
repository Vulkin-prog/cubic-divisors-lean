module

public import CubicDivisors.ExchangeKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restriction and combination of bounds against separated weights -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

variable {H P H₁ Q n g K ε X R L Y δ : ℝ} {M V J i k m : ℕ} {l : ℤ}

variable {S T : Finset ℕ} {f g : ℕ → ℕ} {F G : ℕ → ℕ → ℂ}
variable {α β : ℕ → ℂ}

def mask (p : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℂ) (x y : ℕ) := if p x y then F x y else 0

def trim (p : ℕ → Prop) (α : ℕ → ℂ) (x : ℕ) := if p x then α x else 0

theorem trim_bounded (p : ℕ → Prop) (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) :
    ∀ i ∈ S, ‖trim p α i‖ ≤ 1 := by
  intro i hi
  unfold trim
  split
  · exact hα _ hi
  simp

namespace Rect

theorem congr (h : Rect S F K) (he : ∀ x ∈ S, ∀ y ∈ S, F x y = G x y) :
    Rect S G K := by
  intro α β hα hβ
  refine le_trans (le_of_eq (congrArg norm ?_)) (h α β hα hβ)
  exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ by rw [he x hx y hy]

theorem mono (h : Rect S F K) (hk : K ≤ L) : Rect S F L :=
  fun α β hα hβ ↦ (h α β hα hβ).trans hk

theorem add (h : Rect S F K) (h' : Rect S G L) :
    Rect S (fun x y ↦ F x y + G x y) (K+L) := by
  intro α β hα hβ
  simp only [mul_add,sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (h _ _ hα hβ) (h' _ _ hα hβ))

theorem sub (h : Rect S F K) (h' : Rect S G L) :
    Rect S (fun x y ↦ F x y - G x y) (K+L) := by
  intro α β hα hβ
  simp only [mul_sub,sum_sub_distrib]
  exact (norm_sub_le ..).trans (add_le_add (h _ _ hα hβ) (h' _ _ hα hβ))

theorem sides (h : Rect S F K) (p r : ℕ → Prop) :
    Rect S (mask (fun x y ↦ p x ∧ r y) F) K := by
  intro α β hα hβ
  refine le_trans (le_of_eq (congrArg norm ?_)) (h _ _ (trim_bounded p hα) (trim_bounded r hβ))
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : p x <;> by_cases hy : r y <;> simp [hx,hy,mask,trim]

theorem restrict (h : Rect S F K) (ht : T ⊆ S) : Rect T F K := by
  intro α β hα hβ
  let p := fun x ↦ x ∈ T
  have hb (γ : ℕ → ℂ) (hγ : ∀ i ∈ T, ‖γ i‖ ≤ 1) : ∀ i ∈ S, ‖trim p γ i‖ ≤ 1 := by
    intro i _
    unfold trim
    split
    · exact hγ _ ‹p i›
    simp
  refine le_trans (le_of_eq (congrArg norm ?_)) (h _ _ (hb _ hα) (hb _ hβ))
  trans ∑ x ∈ T, ∑ y ∈ T, trim p α x * trim p β y * F x y
  · apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [trim,trim,ite_eq_left (show p x from hx),ite_eq_left (show p y from hy)]
  trans ∑ x ∈ T, ∑ y ∈ S, trim p α x * trim p β y * F x y
  · refine sum_congr rfl fun x _ ↦ sum_subset ht fun y _ hy ↦ ?_
    unfold trim
    rw [ite_eq_right (show ¬ p y from hy),mul_zero,zero_mul]
  refine sum_subset ht fun x _ hx ↦ ?_
  simp only [trim]
  rw [ite_eq_right (show ¬ p x from hx)]
  simp

end Rect

end
end
end Cubics
