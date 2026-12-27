module

public import CubicDivisors.LowerTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed Riemann integrable tests in the union of the admissible regions -/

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

theorem compact_lower (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ closed ι, |G x| ≤ R)
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt G (closed ι) x)
    (hk : IsCompact S) (hs : S ⊆ region ι) (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S)
    (ht : t < ∫ x in closed ι, G x) :
    ∀ᶠ X in atTop, t < nu F X (C*X) G := by
  refine lower_tests hf hc (fun x hx => hG x (cube_sub hx))
    (fun x hx h => hs (hS x (cube_sub hx) h)) ?_ ?_ ht
  · filter_upwards [inside hk admissible_open hs] with n hn x hx h
    exact hn _ hx (hS x (cube_sub hx) h.ne)
  filter_upwards [hcont] with x hx
  exact Or.inl (hx.mono cube_sub)

/-- The boundedness and almost-everywhere continuity conditions are
the Lebesgue criterion for Riemann integrability on the cube. -/
theorem compact_tests (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ closed ι, |G x| ≤ R)
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt G (closed ι) x)
    (hk : IsCompact S) (hs : S ⊆ region ι) (hS : ∀ x ∈ closed ι, G x ≠ 0 → x ∈ S) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by
  refine tendsto_order.mpr ⟨fun _ ht => compact_lower hf hc hG hcont hk hs hS ht,?_⟩
  intro t ht
  have h : -t < ∫ x in closed ι, (-G) x := by
    simp only [Pi.neg_apply, integral_neg,neg_lt_neg_iff,ht]
  have hb : ∀ x ∈ closed ι, |(-G) x| ≤ R := by
    simpa only [Pi.neg_apply,abs_neg] using hG
  have hh : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt (-G) (closed ι) x := by
    filter_upwards [hcont] with x hx
    exact hx.neg
  filter_upwards [compact_lower hf hc hb hh hk hs
    (by simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using hS) h] with X hx
  rwa [nu_neg, neg_lt_neg_iff] at hx

/-- Lemma 2.1, the usual simplex with any fixed positive margin. -/
theorem lemma_2_1_simplex (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ closed ι, |G x| ≤ R)
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι), ContinuousWithinAt G (closed ι) x)
    (hε : 0 < ε) (hs : ∀ x ∈ closed ι, G x ≠ 0 → (∑ i, x i) ≤ 1 - ε) :
    Tendsto (fun X => nu F X (C*X) G) atTop (𝓝 (∫ x in closed ι, G x)) := by
  let S := closed ι ∩ {x : ι → ℝ | ∑ i, x i ≤ 1 - ε}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  refine compact_tests hf hc hG hcont hk (fun x hx => Or.inl ?_)
    fun x hx h => ⟨hx,hs x hx h⟩
  exact lt_of_le_of_lt hx.2 (by linarith)

end Mass

end
end
end Cubics
