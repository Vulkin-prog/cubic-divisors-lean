module

public import CubicDivisors.BilinearEnergy
public import CubicDivisors.EighthRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 3.2 and a bound with the gcd confined to the second term -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

theorem reciprocal_eighth [NeZero q] (ha : IsUnit a)
    {α β : ℕ → ℂ} (hα : ∀ i ∈ kept q N B j, ‖α i‖ ≤ 1)
    (hβ : ∀ i ∈ kept q N B j, ‖β i‖ ≤ 1) :
    ‖reciprocalSum N B j a α β‖^8 ≤ (N:ℝ)^8 * q * progressionEnergy q N B j ^ 2 := by
  rw [reciprocal_eq]
  refine (bilinear_eighth ha _ hα hβ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast kept_count ..) _

/-- Without a restriction involving the square of the step. -/
theorem bilinear_strong {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) [NeZero q] (B j : ℤ)
      (a : ZMod q) (α β : ℕ → ℂ), 0 < N → N ≤ q → IsUnit a →
      (∀ i ∈ kept q N B j, ‖α i‖ ≤ 1) → (∀ i ∈ kept q N B j, ‖β i‖ ≤ 1) →
      ‖reciprocalSum N B j a α β‖ ≤ K*q^ε*(N:ℝ)^2*
        ((q:ℝ)/N^4+(common q j:ℝ)^2/N)^(1/8:ℝ) := by
  obtain ⟨K,hK,h⟩ := energy_strong (show 0 < ε*4 by positivity)
  refine ⟨2*K,by linarith,?_⟩
  intro q N _ B j a α β hN hn ha hα hβ
  have hq := hN.trans_le hn
  have ht := h q N B j hN hn
  rw [seven_halves hN] at ht
  have hk : 0 ≤ K := by linarith
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show (8:ℕ) ≠ 0 by decide)).mp
  exact (reciprocal_eighth ha hα hβ).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (energy_nonneg _ _) ht 2) (by positivity)).trans
    (eighth_scale (by positivity) (by positivity) hK))

/-- Corollary 3.2, keeping the range of Lemma 3.1 and the original normalization. -/
theorem corollary_3_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) [NeZero q] (B j : ℤ)
      (a : ZMod q) (α β : ℕ → ℂ), 2 ≤ q → j ≠ 0 → 0 < N →
      100*N ≤ q / q.gcd (j^2).natAbs → IsUnit a →
      (∀ i ∈ kept q N B j, ‖α i‖ ≤ 1) → (∀ i ∈ kept q N B j, ‖β i‖ ≤ 1) →
      ‖reciprocalSum N B j a α β‖ ≤ K*q^ε*(N:ℝ)^2*(common q j:ℝ)*
        ((q:ℝ)/N^4+1/N)^(1/8:ℝ) := by
  obtain ⟨K,hK,h⟩ := bilinear_strong hε
  refine ⟨K,hK,?_⟩
  intro q N _ B j a α β hq _ hN hm ha hα hβ
  have hn : N ≤ q := by have := hm.trans (Nat.div_le_self ..); omega
  have hk : 0 ≤ K := by linarith
  refine (h q N B j a α β hN hn ha hα hβ).trans ?_
  rw [mul_assoc (K*q^ε*(N:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (compare_gcd (by positivity) (by positivity)
    (common_one (hN.trans_le hn) j)) (by positivity)

end
end
end Cubics
