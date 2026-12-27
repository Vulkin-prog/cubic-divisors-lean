module

public import CubicDivisors.TileMeasures
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real product integrals in one or two coordinates -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mesh

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {x y a b : ι → ℝ} {v u : ι → ℕ}
variable {n : ℕ} {R ε : ℝ} {V : Set (ι → ℝ)} {G : (ι → ℝ) → ℝ}

theorem one_integral (g : (Fin 1 → ℝ) → ℝ) :
    (∫ z, g z) = ∫ r : ℝ, g (fun _ => r) :=
  ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' g |>.symm

def shear : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.shearAddRight ℝ).symm.trans MeasurableEquiv.finTwoArrow.symm

theorem shear_apply (x r : ℝ) : shear (x,r) = ![x,r-x] := by
  ext i
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · rfl
  · change -x + r = r-x
    ring

theorem shear_volume : MeasurePreserving shear := by
  have hh : MeasurePreserving (MeasurableEquiv.shearAddRight ℝ) :=
    measurePreserving_prod_add _ _
  exact ((volume_preserving_finTwoArrow ℝ).symm _).comp (hh.symm _)

theorem pair_integral {g : (Fin 2 → ℝ) → ℝ} (hg : Integrable g) :
    (∫ z, g z) = ∫ r : ℝ, ∫ x : ℝ, g ![x,r-x] := by
  have hi : Integrable (g ∘ shear) :=
    (shear_volume.integrable_comp_emb shear.measurableEmbedding).mpr hg
  rw [← shear_volume.integral_comp' g]
  have hh := integral_prod_symm _ hi
  simp only [Function.comp_apply,shear_apply] at hh
  exact hh

end Mesh

end
end
end Cubics
