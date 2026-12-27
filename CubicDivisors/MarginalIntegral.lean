module

public import CubicDivisors.TestEstimates
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating out the extra prime on the joint open region -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Charge

open Cubics.Mass
open Filter MeasureTheory
open scoped Topology
variable {Z Y T R x y a b r s u t c X C : ℝ} {P Q : Finset ℕ}
variable {p q m k : ℕ} {v : Fin k → ℕ} {G : (Fin k → ℝ) → ℝ}

open Cubics.Mesh Cubics.Summation
open scoped Polynomial
variable {F : ℤ[X]} {z : Fin k → ℝ} {w : Fin (k+1) → ℝ}

def liftPoint (p : ℝ × (Fin k → ℝ)) : Fin (k+1) → ℝ := Fin.cons p.1 p.2

theorem lift_eq :
    liftPoint (k:=k) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  funext p
  change _ = Fin.insertNth (α := fun _ : Fin (k+1) => ℝ) 0 p.1 p.2
  rw [Fin.insertNth_zero]
  simp [liftPoint]

theorem slice_integral (h : Test G) (z : Fin k → ℝ) :
    (∫ s : ℝ, marginal G (liftPoint (s,z))) = G z * roof (span z) := by
  have he : (fun s : ℝ => marginal G (liftPoint (s,z))) =
      (Set.Ioo 0 (roof (span z))).indicator (fun _ => G z) := by
    ext s
    simp [marginal,liftPoint,Set.indicator]
  rw [he,integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,sub_zero,smul_eq_mul]
  by_cases hz : G z = 0
  · rw [hz,mul_zero,zero_mul]
  rw [max_eq_left (roof_pos (h.support z hz).1.2).le,mul_comm]

theorem Test.marginal_formula (h : Test G) :
    Integrable (fun z => G z * roof (span z)) ∧
    (∫ w, marginal G w) = ∫ z, G z * roof (span z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
  have hi : Integrable (marginal G ∘ e.symm) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr h.marginal_integrable
  have hj := hi.integral_prod_right
  have he := integral_prod_symm _ hi
  rw [← hmp.integral_comp' (marginal G)]
  have hh : liftPoint (k:=k) = ⇑e.symm := lift_eq
  simp only [Function.comp_apply,← hh,slice_integral h] at hj he ⊢
  exact ⟨hj,he⟩

end Charge

end
end
end Cubics
