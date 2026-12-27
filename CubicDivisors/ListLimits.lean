module

public import CubicDivisors.CompactTests
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ordered prime list lemma, including its lower limit formulation -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open MeasureTheory Mesh
variable {G J : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {w : (ι → ℕ) → ℝ}

/-- Lemma 2.1, the region beyond the simple counting threshold.
The distinguished coordinate need not be last. -/
theorem lemma_2_1_triangle (hf : Cubic F) (hc : 1 ≤ C) (hG : ContinuousOn G (closed ι))
    (hk : IsCompact S) (hs : ∀ x ∈ S, triangle (rest i x) (x i))
    (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by
  obtain ⟨R,hR⟩ := (show IsCompact (closed ι) from isCompact_Icc).exists_bound_of_continuousOn hG
  refine compact_tests hf hc (R := R)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hR x hx) ?_ hk
    (fun x hx => in_domain (hs x hx)) hS
  filter_upwards [ae_cube] with x hx
  exact hG _ (cube_sub hx)

/-- Nonnegative tests can cross the internal face of the union.
A lower bound only needs continuity at the points where the test is positive. -/
theorem lower_limit (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ cube ι, 0 ≤ G x ∧ G x ≤ R)
    (hs : ∀ x ∈ cube ι, G x ≠ 0 → admissible x ∧ ContinuousWithinAt G (cube ι) x) :
    (((∫ x in closed ι, G x) : ℝ) : EReal) ≤
      liminf (fun X => (nu F X (C*X) G : EReal)) atTop := by
  refine (le_liminf_iff).mpr fun y hy => ?_
  obtain ⟨t,ht,hu⟩ := EReal.exists_between_coe_real hy
  filter_upwards [positive_tests hf hc hG hs (EReal.coe_lt_coe_iff.mp hu)] with X hx
  exact ht.trans (EReal.coe_lt_coe hx)

/-- Lemma 2.1, open-set lower bound for either region or their union. -/
theorem lemma_2_1_open (hf : Cubic F) (hc : 1 ≤ C)
    (hG : ∀ x ∈ closed ι, 0 ≤ G x ∧ G x ≤ R) (ho : IsOpen S)
    (hs : S ⊆ region ι) (hcont : ContinuousOn G S)
    (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    (((∫ x in closed ι, G x) : ℝ) : EReal) ≤
      liminf (fun X => (nu F X (C*X) G : EReal)) atTop := by
  refine lower_limit hf hc (fun x hx => hG _ (cube_sub hx)) fun x hx h => ?_
  have hxs := hS x (cube_sub hx) h
  exact ⟨hs hxs,((hcont x hxs).continuousAt (ho.mem_nhds hxs)).continuousWithinAt⟩

end Mass

end
end
end Cubics
