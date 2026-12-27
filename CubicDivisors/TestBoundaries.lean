module

public import CubicDivisors.TestGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Null boundaries of the one- and two-coordinate cuts -/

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

def Stable (f : (Fin k → ℝ) → Prop) :=
  ∀ᵐ z ∂volume, ∀ᶠ u in 𝓝 z, f u ↔ f z

theorem coordinate_diff (i : Fin k) (t : ℝ) :
    ∀ᵐ z : Fin k → ℝ, z i ≠ t := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.pi_eval_preimage_null (fun _ : Fin k => (volume : Measure ℝ))
    (i:=i) (s:={t}) (measure_singleton t)

theorem pair_diff (t : ℝ) : ∀ᵐ z : Fin 2 → ℝ, z 0 + z 1 ≠ t := by
  have hh : ∀ᵐ z ∂(volume : Measure ℝ).prod volume, z.1 + (z.2:ℝ) ≠ t := by
    refine (Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const).measurableSet).mpr ?_
    filter_upwards with x
    rw [ae_iff]
    have he : {y : ℝ | ¬ (x,y).1 + (x,y).2 ≠ t} = {t-x} := by
      ext y;simp only [Set.mem_ofPred_eq,not_not,Set.mem_singleton_iff];constructor <;> intro <;> linarith
    change volume {y : ℝ | ¬ (x,y).1 + (x,y).2 ≠ t} = 0
    rw [he,measure_singleton]
  exact (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.ae hh

theorem stable_between {g : (Fin k → ℝ) → ℝ} (hg : Continuous g)
    (hd : ∀ t, ∀ᵐ z, g z ≠ t) (a b : ℝ) :
    Stable (fun z => a < g z ∧ g z < b) := by
  filter_upwards [hd a,hd b] with z h₁ h₂
  have ht := hg.tendsto z
  rcases h₁.lt_or_gt with h|h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with u hu
    simp [not_lt_of_ge h.le,not_lt_of_ge hu.le]
  rcases h₂.lt_or_gt with g'|g'
  · filter_upwards [ht.eventually (Ioo_mem_nhds h g')] with u hu
    exact iff_of_true hu ⟨h,g'⟩
  filter_upwards [ht.eventually (lt_mem_nhds g')] with u hu
  simp [not_lt_of_ge g'.le,not_lt_of_ge hu.le]

theorem stable_ite {f : (Fin k → ℝ) → Prop} [DecidablePred f]
    (hs : Stable f) (hg : Continuous G) :
    ∀ᵐ z, ContinuousAt (fun z => if f z then G z else 0) z := by
  filter_upwards [hs] with z hz
  by_cases hh : f z
  · apply hg.continuousAt.congr
    filter_upwards [hz] with y hy
    exact (ite_eq_left (hy.mpr hh)).symm
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [hz] with y hy
    exact (ite_eq_right (mt hy.mp hh)).symm

theorem open_ite {f : (Fin k → ℝ) → Prop} [DecidablePred f]
    (hs : IsOpen {z | f z}) (hg : Continuous G) (hz : f z) :
    ContinuousAt (fun z => if f z then G z else 0) z := by
  apply hg.continuousAt.congr
  filter_upwards [hs.mem_nhds hz] with y hy
  exact (ite_eq_left hy).symm

end Charge

end
end
end Cubics
