module

public import CubicDivisors.TestSupport
import CubicDivisors.CompactTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordered-list limits for the positive part and the subtraction -/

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

theorem full_integral (hs : ∀ z, G z ≠ 0 → z ∈ closed (Fin k)) :
    (∫ z in closed (Fin k), G z) = ∫ z, G z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    by_contra ht;exact hz (hs z ht)

theorem integrable_full (hb : ∀ z, 0 ≤ G z ∧ G z ≤ 10)
    (hs : ∀ z, G z ≠ 0 → z ∈ closed (Fin k))
    (hc : ∀ z, G z ≠ 0 → ContinuousAt G z) : Integrable G := by
  have hh : ∀ z ∈ cube (Fin k), |G z| ≤ 10 :=
    fun z _ => by rw [abs_of_nonneg (hb z).1];exact (hb z).2
  have he : IntegrableOn G (closed (Fin k)) := by
    refine (integral_limit hh isOpen_univ (fun _ _ _ => Set.mem_univ _) ?_).1
    filter_upwards with z
    by_cases hz : G z = 0
    · exact Or.inr ⟨hz,fun _ _ => (hb _).1⟩
    exact Or.inl (hc z hz).continuousWithinAt
  have hg : (closed (Fin k)).indicator G = G := by
    funext z
    by_cases hz : z ∈ closed (Fin k)
    · exact Set.indicator_of_mem hz _
    rw [Set.indicator_of_notMem hz]
    exact (not_ne_iff.mp (mt (hs z) hz)).symm
  exact hg ▸ he.integrable_indicator measurableSet_Icc

theorem Test.marginal_integrable (h : Test G) : Integrable (marginal G) :=
  integrable_full h.marginal_bound (fun _ => h.marginal_support) (fun _ => h.marginal_positive)

theorem Test.marginal_estimate (h : Test G) (hf : Cubic F) (hc : 1 ≤ C) :
    Lower (fun X => nu F X (C*X) (marginal G)) (∫ z, marginal G z) := by
  intro t ht
  apply positive_tests hf hc (fun z _ => h.marginal_bound z)
    (fun z _ hz => ⟨marginal_admissible hz,(h.marginal_positive hz).continuousWithinAt⟩)
  rwa [full_integral (fun _ => h.marginal_support)]

theorem sub_ne (hz : subtraction G z ≠ 0) : G z ≠ 0 :=
  left_ne_zero_of_mul hz

theorem Test.sub_bound (h : Test G) (z : Fin k → ℝ) :
    0 ≤ subtraction G z ∧ subtraction G z ≤ 10 := by
  by_cases hh : G z = 0
  · simp [subtraction,hh]
  obtain ⟨hl,hu⟩ := (h.support z hh).1
  have hb := h.bound z
  exact ⟨mul_nonneg hb.1 (by linarith),
    (mul_le_of_le_one_right hb.1 (by linarith : 1 - span z ≤ 1)).trans hb.2⟩

theorem Test.sub_integrable (h : Test G) : Integrable (subtraction G) :=
  integrable_full h.sub_bound (fun z hz => (h.support z (sub_ne hz)).2)
    fun z hz => (h.positive z (sub_ne hz)).mul
      (continuousAt_const.sub span_cont.continuousAt)

theorem Test.sub_limit (h : Test G) (hf : Cubic F) (hc : 1 ≤ C) :
    Tendsto (fun X => nu F X (C*X) (subtraction G)) atTop (𝓝 (∫ z, subtraction G z)) := by
  rw [← full_integral (fun z hz => (h.support z (sub_ne hz)).2)]
  refine lemma_2_1_simplex hf hc (R:=10) (fun z _ => ?_) ?_
    (by norm_num : (0:ℝ) < 1/5) ?_
  · rw [abs_of_nonneg (h.sub_bound z).1];exact (h.sub_bound z).2
  · filter_upwards [ae_restrict_of_ae h.regular] with z hz
    exact (hz.mul (continuousAt_const.sub span_cont.continuousAt)).continuousWithinAt
  · intro z _ hz
    change span z ≤ _
    linarith [(h.support z (sub_ne hz)).1.2]

end Charge

end
end
end Cubics
