module

public import CubicDivisors.TileLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Box sums and the Lebesgue integral on the closed unit cube -/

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

def closed (ι : Type*) := Set.Icc (0:ι → ℝ) 1

omit [Fintype ι] in
theorem cube_sub : cube ι ⊆ closed ι := fun _ hx =>
  ⟨fun i => (mem_cube.mp hx i).1.le,fun i => (mem_cube.mp hx i).2⟩

theorem cube_restrict : volume.restrict (closed ι) = volume.restrict (cube ι) :=
  Measure.restrict_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc
    (μ := fun _ : ι => (volume : Measure ℝ)) (f := 0) (g := 1)).symm

theorem measurable_cell (a b : ι → ℝ) : MeasurableSet (cell a b) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc

theorem ae_cube : ∀ᵐ x ∂volume.restrict (closed ι), x ∈ cube ι := by
  rw [cube_restrict]
  exact ae_restrict_mem (measurable_cell _ _)

theorem const_integrable (R : ℝ) :
    Integrable (fun _ => R) (volume.restrict (closed ι)) :=
  integrableOn_const isCompact_Icc.measure_lt_top.ne

theorem step_integrable (V : Set (ι → ℝ)) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    Integrable (step V n w) (volume.restrict (closed ι)) :=
  integrable_finsetSum _ fun v _ => (const_integrable (w v)).indicator (measurable_cell _ _)

theorem step_integral (V : Set (ι → ℝ)) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    (∫ x in closed ι, step V n w x) =
      ∑ v ∈ indexSet V n, (∏ i, (upper n v i - lower n v i)) * w v := by
  unfold step
  rw [integral_finsetSum]
  · refine sum_congr rfl fun v hv => ?_
    have h := (mem_filter.mp hv).1
    have hm : MeasurableSet (tile n v) := measurable_cell _ _
    rw [integral_indicator_const _ hm, measureReal_def, Measure.restrict_apply hm,
      Set.inter_eq_self_of_subset_left ((tile_subset h).trans cube_sub),smul_eq_mul]
    exact congrArg (· * w v) (Real.volume_pi_Ioc_toReal
      (show lower n v ≤ upper n v from fun i => (sides h i).2.1))
  · exact fun v _ => (const_integrable (w v)).indicator (measurable_cell _ _)

theorem integral_limit (hG : ∀ y ∈ cube ι, |G y| ≤ R) (hV : IsOpen V)
    (hs : ∀ x ∈ cube ι, G x ≠ 0 → x ∈ V)
    (hc : ∀ᵐ x ∂volume.restrict (closed ι),
      ContinuousWithinAt G (cube ι) x ∨ (G x = 0 ∧ ∀ y ∈ cube ι, 0 ≤ G y)) :
    Integrable G (volume.restrict (closed ι)) ∧
    Tendsto (fun n => ∫ x in closed ι, minor V G n x) atTop (𝓝 (∫ x in closed ι, G x)) := by
  have hm : ∀ n : ℕ, AEStronglyMeasurable (minor V G n) (volume.restrict (closed ι)) :=
    fun n => (step_integrable V n _).aestronglyMeasurable
  have ht : ∀ᵐ x ∂volume.restrict (closed ι),
      Tendsto (fun n => minor V G n x) atTop (𝓝 (G x)) := by
    filter_upwards [ae_cube,hc] with x hx h
    exact minor_limit hG hx hV (hs x hx) h
  refine ⟨(const_integrable R).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm (const_integrable R) ?_ ht⟩
  · filter_upwards [ae_cube] with x hx
    rw [Real.norm_eq_abs]
    exact hG x hx
  · intro n
    filter_upwards [ae_cube] with x hx
    rw [Real.norm_eq_abs]
    exact minor_abs hG hx V n

end Mesh

end
end
end Cubics
