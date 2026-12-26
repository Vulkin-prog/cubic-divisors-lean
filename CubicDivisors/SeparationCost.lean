module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation by iterated absolutely convergent integrals -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

variable {X Y : Type*}

/-- A certificate for a superposition of products. At a leaf the two sup-norm
bounds pay for normalizing the factors. At a continuous superposition we
integrate the pointwise cost, including the absolute value of any scalar. -/
inductive Cost : (X → Y → ℂ) → ℝ → Prop
  | tensor (f : X → ℂ) (g : Y → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : ∀ x, ‖f x‖ ≤ a) (hg : ∀ y, ‖g y‖ ≤ b) :
      Cost (fun x y ↦ f x * g y) (a*b)
  | integral (F : ℝ → X → Y → ℂ) (K : ℝ → ℝ)
      (h : ∀ u, Cost (F u) (K u)) (hK : Integrable K)
      (hF : ∀ x y, Integrable (fun u ↦ F u x y)) :
      Cost (fun x y ↦ ∫ u, F u x y) (∫ u, K u)
  | mono {F : X → Y → ℂ} {A B : ℝ} (h : Cost F A) (hle : A ≤ B) : Cost F B

variable {F : X → Y → ℂ} {A : ℝ}

theorem Cost.nonneg (h : Cost F A) : 0 ≤ A := by
  induction h with
  | tensor f g a b ha hb => exact mul_nonneg ha hb
  | integral F K h hK hF ih => exact integral_nonneg ih
  | mono h hle ih => exact ih.trans hle

theorem Cost.pullback {X' Y' : Type*} (h : Cost F A) (u : X' → X) (v : Y' → Y) :
    Cost (fun x y ↦ F (u x) (v y)) A := by
  induction h with
  | tensor f g a b ha hb hf hg =>
    exact .tensor (f ∘ u) (g ∘ v) a b ha hb (fun x ↦ hf _) (fun y ↦ hg _)
  | integral F K h hK hF ih =>
    exact .integral (fun t x y ↦ F t (u x) (v y)) K ih hK (fun x y ↦ hF _ _)
  | mono h hle ih => exact ih.mono hle

theorem Cost.weight (h : Cost F A) (u : X → ℂ) (v : Y → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ x, ‖u x‖ ≤ a) (hv : ∀ y, ‖v y‖ ≤ b) :
    Cost (fun x y ↦ u x * v y * F x y) (a*b*A) := by
  induction h with
  | tensor f g c d hc hd hf hg =>
    have h₁ := Cost.tensor (fun x ↦ u x*f x) (fun y ↦ v y*g y) (a*c) (b*d)
      (mul_nonneg ha hc) (mul_nonneg hb hd)
      (fun x ↦ by rw [norm_mul]; exact mul_le_mul (hu x) (hf x) (norm_nonneg _) ha)
      (fun y ↦ by rw [norm_mul]; exact mul_le_mul (hv y) (hg y) (norm_nonneg _) hb)
    simpa only [mul_mul_mul_comm] using h₁
  | integral G K h hK hG ih =>
    simp_rw [← integral_const_mul]
    exact .integral (fun t x y ↦ u x * v y * G t x y) (fun t ↦ a*b*K t) ih
      (hK.const_mul _) (fun x y ↦ (hG x y).const_mul _)
  | mono h hle ih => exact ih.mono (mul_le_mul_of_nonneg_left hle (mul_nonneg ha hb))

end Separation

end
end
end Cubics
