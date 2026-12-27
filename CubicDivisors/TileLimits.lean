module

public import CubicDivisors.TileSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise convergence of the inner box sums -/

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

theorem minor_abs (hG : ∀ y ∈ cube ι, |G y| ≤ R) (hx : x ∈ cube ι) (V : Set (ι → ℝ)) (n : ℕ) :
    |minor V G n x| ≤ R := by
  rw [minor_eq hx]
  split
  · exact abs_le.mpr ⟨below_ge fun y hy =>
      (abs_le.mp (hG y (tile_subset (address_mem hx n) hy))).1,
      (below_le hG hx n).trans (abs_le.mp (hG x hx)).2⟩
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hG x hx)

theorem minor_le (hG : ∀ y ∈ cube ι, |G y| ≤ R) (hx : x ∈ cube ι) (n : ℕ)
    (h : G x < 0 → upper n (address n x) ∈ V) :
    minor V G n x ≤ G x := by
  rw [minor_eq hx]
  split
  · exact below_le hG hx n
  · exact le_of_not_gt (mt h ‹_›)

theorem minor_limit (hG : ∀ y ∈ cube ι, |G y| ≤ R) (hx : x ∈ cube ι) (hV : IsOpen V)
    (hs : G x ≠ 0 → x ∈ V)
    (hc : ContinuousWithinAt G (cube ι) x ∨ (G x = 0 ∧ ∀ y ∈ cube ι, 0 ≤ G y)) :
    Tendsto (fun n => minor V G n x) atTop (𝓝 (G x)) := by
  have he : ∀ᶠ n : ℕ in atTop, G x ≠ 0 → upper n (address n x) ∈ V := by
    by_cases hz : G x = 0
    · exact Eventually.of_forall fun _ h => False.elim (h hz)
    filter_upwards [inside isCompact_singleton hV (Set.singleton_subset_iff.mpr (hs hz))]
      with n hn _
    exact hn x hx (Set.mem_singleton x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : ∃ δ > 0, ∀ y ∈ cube ι, dist y x < δ → G x - ε/2 ≤ G y := by
    rcases hc with hc|⟨hz,hpos⟩
    · obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by linarith)
      refine ⟨δ,hd,fun y hy hyx => ?_⟩
      have hh := hδ hy hyx
      rw [Real.dist_eq,abs_lt] at hh
      linarith
    · refine ⟨1,one_pos,fun y hy _ => ?_⟩
      linarith [hpos y hy]
  obtain ⟨δ,hδ,hd⟩ := hd
  filter_upwards [shrink.eventually (gt_mem_nhds hδ),he] with n hn hv
  rw [Real.dist_eq,minor_eq hx]
  split
  · have hh : G x - ε/2 ≤ below G n (address n x) :=
      below_ge fun y hy => hd y (tile_subset (address_mem hx n) hy)
        ((width (tile_address hx n) hy).trans_lt hn)
    rw [abs_lt]
    constructor <;> linarith [below_le hG hx n]
  · have hz := not_ne_iff.mp (mt hv ‹_›)
    rwa [hz,sub_zero,abs_zero]

end Mesh

end
end
end Cubics
