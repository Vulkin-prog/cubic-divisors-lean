module

public import CubicDivisors.UniformSelections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower approximation for the arithmetic mean of ordered lists -/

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

theorem lower_tests (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ cube ι, |G x| ≤ R)
    (hs : ∀ x ∈ cube ι, G x ≠ 0 → admissible x)
    (hneg : ∀ᶠ n : ℕ in atTop, ∀ x ∈ cube ι,
      G x < 0 → admissible (upper n (address n x)))
    (hcont : ∀ᵐ x ∂volume.restrict (closed ι),
      ContinuousWithinAt G (cube ι) x ∨ (G x = 0 ∧ ∀ y ∈ cube ι, 0 ≤ G y))
    (ht : t < ∫ x in closed ι, G x) :
    ∀ᶠ X in atTop, t < nu F X (C*X) G := by
  obtain ⟨_,hl⟩ := integral_limit hG admissible_open hs hcont
  obtain ⟨n,hn,hu⟩ := (hneg.and (hl.eventually (lt_mem_nhds ht))).exists
  have he := (nu_step hf hc n (below G n)).eventually (lt_mem_nhds hu)
  filter_upwards [eventually_gt_atTop (1:ℝ),he] with X hx hX
  have hp : 0 < X := by linarith
  exact lt_of_lt_of_le hX (nu_mono F hp (hx.trans_le (le_mul_of_one_le_left hp.le hc))
    fun x hx' => minor_le hG hx' _ (hn _ hx'))

theorem positive_tests (hf : Cubic F) (hc : 1 ≤ C) (hG : ∀ x ∈ cube ι, 0 ≤ G x ∧ G x ≤ R)
    (hs : ∀ x ∈ cube ι, G x ≠ 0 → admissible x ∧ ContinuousWithinAt G (cube ι) x)
    (ht : t < ∫ x in closed ι, G x) :
    ∀ᶠ X in atTop, t < nu F X (C*X) G := by
  refine lower_tests hf hc (R := R) (fun x hx => ?_) (fun x hx h => (hs _ hx h).1)
    (Eventually.of_forall fun _ x hx h => False.elim (not_lt_of_ge (hG x hx).1 h)) ?_ ht
  · rw [abs_of_nonneg (hG _ hx).1]
    exact (hG _ hx).2
  filter_upwards [ae_cube] with x hx
  by_cases hz : G x = 0
  · exact .inr ⟨hz,fun y hy => (hG y hy).1⟩
  exact .inl (hs x hx hz).2

end Mass

end
end
end Cubics
