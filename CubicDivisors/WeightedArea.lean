module

public import CubicDivisors.PairSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both index losses are integrable together, uniformly in the smooth support -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

variable {A : ℝ} {i : ℤ × ℤ} {J : ℕ}

theorem power_two (h : 0 ≤ Y) (ε : ℝ) :
    (4*Y^2)^(ε/2) = 4^(ε/2)*Y^ε := by
  rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul h]
  rw [show ((2:ℕ):ℝ)*(ε/2) = ε by push_cast;ring]

theorem pair_budget (h : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y → PairBudget B C₁ D Y (C*Y^ε) := by
  obtain ⟨K,hK,hk⟩ := smooth_card (half_pos hε)
  obtain ⟨L,hL,hl⟩ := projective_area h (half_pos hε)
  let C := (K+L)*4^(ε/2)
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ K+L) (one_le_rpow (by norm_num) (half_pos hε).le)
  refine ⟨C,hc,fun Y hY => ?_⟩
  have hy : 1 ≤ Y := by linarith
  have he : C*Y^ε = (K+L)*(4*Y^2)^(ε/2) := by rw [power_two (by linarith), ← mul_assoc]
  refine ⟨one_le_mul_of_one_le_of_one_le hc (one_le_rpow hy hε.le),?_,?_⟩
  · intro b hb hh
    rw [he]
    exact (hk b Y hb (by linarith)).trans (mul_le_mul (by linarith)
      (rpow_le_rpow (by positivity) (by nlinarith) (half_pos hε).le)
      (by positivity) (by positivity))
  · intro U T d S hu hU ht hd hd' hs
    have hu' : 0 < U := by linarith
    have hf : 4*U*d ≤ 4*Y^2 := by rw [sq,← mul_assoc];gcongr
    rw [he]
    exact (hl U T d S hu ht hd hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (rpow_le_rpow (by positivity) hf (half_pos hε).le)
        (by positivity) (by positivity)) (by positivity))

theorem weighted_area (h : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y U A : ℝ) (m : ℕ) (S : Finset (ℤ × ℤ)),
      2 ≤ Y → 1 ≤ 2*U → U ≤ Y → 1 ≤ A → 0 < m → (m:ℝ) ≤ Y →
      (∀ i ∈ S, PairRange B C₁ D U A Y i) →
      (∑ i ∈ S, pricePair B C₁ D m U i) ≤ C*Y^ε*A*U^2 := by
  obtain ⟨K,hK,hk⟩ := pair_budget h (by linarith : 0 < ε/3)
  refine ⟨6*K^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK),?_⟩
  intro Y U A m S hY hu hU ha hm hm' hs
  refine (price_total_pairs (hk _ hY) hY hu hU ha hm hm' hs).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast (by linarith : 0 ≤ Y)]
  rw [show ε/3*((3:ℕ):ℝ) = ε by push_cast;ring]
  ring

end Summation

end
end
end Cubics
