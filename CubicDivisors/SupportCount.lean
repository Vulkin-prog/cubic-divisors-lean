module

public import CubicDivisors.SupportPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The number of supported integers uniformly in the controlling integer -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

theorem price_total (hε : 0 < ε) (d m : ℕ) :
    (∑ e ∈ Fintype.piFinset (fun _p : d.primeFactors => range m), price d ε e) ≤
      (max 1 (geometric ε))^d.primeFactors.card := by
  let f (p : d.primeFactors) (i : ℕ) := ((p.val:ℝ)^(-ε))^i
  refine (prod_univ_sum (fun _ : d.primeFactors => range m) f).symm.le.trans ?_
  have h := geometric_pos hε
  refine (prod_le_prod₀ (g := fun _ => max 1 (geometric ε)) (fun _ _ =>
    sum_nonneg fun _ _ => by unfold f;positivity) ?_).trans_eq ?_
  · intro p _
    exact (geometric_cost hε (Nat.mem_primeFactors.mp p.prop).1 m).trans (le_max_right ..)
  · simp

theorem finite_support (hε : 0 < ε) (hd : 0 < d) (hL : 0 < L)
    (hs : ∀ b ∈ S, 0 < b ∧ (b:ℝ) ≤ L ∧ On b d) :
    (S.card:ℝ) ≤ L^ε * (max 1 (geometric ε))^d.primeFactors.card := by
  have hc : Set.InjOn (code d) S := by
    intro x hx y hy he
    have hu := recover hd (hs x hx).1 (hs x hx).2.2
    have hv := recover hd (hs y hy).1 (hs y hy).2.2
    exact hu.trans ((congrArg (fun e : d.primeFactors → ℕ =>
      ∏ p : d.primeFactors, (p:ℕ) ^ e p) he).trans hv.symm)
  have he : S.image (code d) ⊆ Fintype.piFinset (fun _p : d.primeFactors => range ⌊L⌋₊) := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := hs _ hb
    exact mem_range.mpr ((Nat.factorization_lt _ h.1.ne').trans_le (Nat.le_floor h.2.1))
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ b ∈ S, L^ε * price d ε (code d b) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hb₀,hb₁,hb₂⟩ := hs b hb
      rw [code_price hd hb₀ hb₂,rpow_neg (by positivity),← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (rpow_le_rpow (by positivity) hb₁ hε.le)
    _ = L^ε * ∑ e ∈ S.image (code d), price d ε e := by rw [sum_image hc,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg he (fun e _ _ =>
        prod_nonneg fun _ _ => by positivity)).trans (price_total hε d _)

theorem support_bound (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) (L : ℝ) (S : Finset ℕ), 0 < d → 0 < L →
      (∀ b ∈ S, 0 < b ∧ (b:ℝ) ≤ L ∧ On b d) →
      (S.card:ℝ) ≤ K * (L*d)^ε := by
  obtain ⟨K,hK,h⟩ := omega_bound (geometric ε) hε
  refine ⟨K,hK,fun d L S hd hL hs => (finite_support hε hd hL hs).trans ?_⟩
  rw [mul_rpow hL.le (by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h d hd) (by positivity)

end Summation

end
end
end Cubics
