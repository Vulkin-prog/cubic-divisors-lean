module

public import CubicDivisors.LongProgressions
public import CubicDivisors.ShortProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 3.1 with a linear gcd loss and a separate term for arbitrary lengths -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

include hq hN in
theorem energy_uniform (ht : DivisorCost q t) (B j : ℤ) :
    progressionEnergy q N B j ≤
      28*t*(N:ℝ)^2*(1+common q j * (N:ℝ)/scale q N) + common q j * (N:ℝ)^4/q := by
  by_cases hm : 2 * (common q j:ℝ) ≤ scale q N
  · exact (short_energy hq hN hm ht B).trans (le_add_of_nonneg_right (by positivity))
  have hw := scale_pos hq hN
  have he : 1 ≤ 2*(common q j:ℝ)/scale q N := by
    rw [le_div_iff₀ hw,one_mul]
    exact (not_le.mp hm).le
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (N:ℝ)^3 by positivity)
  have ht' := mul_le_mul_of_nonneg_right (show 2 ≤ 28*t by linarith [ht.1])
    (show 0 ≤ (N:ℝ)^2*(1+common q j * (N:ℝ)/scale q N) by positivity)
  apply (long_energy hq N B j).trans
  have hs := sq_nonneg (N:ℝ)
  linear_combination ht' + he' + 2 * hs

include hq hN in
theorem energy_scaled (ht : DivisorCost q t) (h : N ≤ q) (B j : ℤ) :
    progressionEnergy q N B j ≤
      29*t*(N:ℝ)^2*(1+common q j * (N:ℝ)/scale q N) := by
  have hw := scale_pos hq hN
  have hu : 1 ≤ scale q N := by
    have hh : (1:ℝ) ≤ (q:ℝ)/N :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast h)
    simpa only [Real.sqrt_one,scale] using sqrt_le_sqrt hh
  have he : (N:ℝ) * scale q N ≤ q := by
    have h' := mul_le_mul_of_nonneg_right (show scale q N ≤ scale q N ^ 2 by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) N)
    rw [mul_comm,←scale_sq hN q]
    exact h'
  have hi := mul_le_mul_of_nonneg_left he
    (show 0 ≤ common q j * (N:ℝ)^3 by positivity)
  have hb : common q j * (N:ℝ)^4/q ≤ common q j * (N:ℝ)^3/scale q N := by
    rw [div_le_div_iff₀ (by positivity) hw]
    linarith only [hi]
  have ht' := mul_le_mul_of_nonneg_right ht.1
    (show 0 ≤ (N:ℝ)^2*(1+common q j * (N:ℝ)/scale q N) by positivity)
  apply (energy_uniform hq hN ht B j).trans
  have hs := sq_nonneg (N:ℝ)
  linear_combination hb + ht' + hs

include hN in
theorem seven_halves : (N:ℝ) ^ (7/2:ℝ) = (N:ℝ)^3 * √(N:ℝ) := by
  rw [show (7/2:ℝ) = (↑(3:ℕ):ℝ) + 1/2 by norm_num,rpow_add (by positivity),
    rpow_natCast,sqrt_eq_rpow]

include hN in
theorem rescale_energy (q : ℕ) (g : ℝ) :
    (N:ℝ)^2 * (1+g*N/scale q N) =
      (N:ℝ)^2 + g * (N:ℝ)^(7/2:ℝ) / √(q:ℝ) := by
  rw [seven_halves hN,scale,sqrt_div (by positivity),div_div_eq_mul_div]
  ring

/-- All lengths, with no restriction on the step or its square. -/
theorem energy_all {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 0 < q → 0 < N →
      progressionEnergy q N B j ≤
        K*q^ε * ((N:ℝ)^2 + (common q j:ℝ) * (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) +
        (common q j:ℝ)*(N:ℝ)^4/q := by
  obtain ⟨K,hK,h⟩ := divisor_cost hε
  refine ⟨28*K,by linarith,fun q N B j hq hN ↦ ?_⟩
  rw [←rescale_energy hN]
  exact (energy_uniform hq hN (h q hq) B j).trans_eq (by ring)

/-- Stronger version of Lemma 3.1 for every length up to the modulus. -/
theorem energy_strong {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 0 < N → N ≤ q →
      progressionEnergy q N B j ≤
        K*q^ε * ((N:ℝ)^2 + (common q j:ℝ) * (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) := by
  obtain ⟨K,hK,h⟩ := divisor_cost hε
  refine ⟨29*K,by linarith,fun q N B j hN hn ↦ ?_⟩
  have hq := hN.trans_le hn
  rw [←rescale_energy hN]
  exact (energy_scaled hq hN (h q hq) hn B j).trans_eq (by ring)

/-- Lemma 3.1 in the range and normalization of the paper. -/
theorem lemma_3_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q N : ℕ) (B j : ℤ), 2 ≤ q → j ≠ 0 → 0 < N →
      100*N ≤ q / q.gcd (j^2).natAbs →
      progressionEnergy q N B j ≤
        K*q^ε * (common q j:ℝ)^4 * ((N:ℝ)^2 + (N:ℝ)^(7/2:ℝ)/√(q:ℝ)) := by
  obtain ⟨K,hK,h⟩ := energy_strong hε
  refine ⟨K,hK,fun q N B j hq _ hN hm ↦ ?_⟩
  have hn : N ≤ q := by have := hm.trans (Nat.div_le_self ..); omega
  have hg := common_one (hN.trans_le hn) j
  apply (h q N B j hN hn).trans
  rw [mul_assoc (K*q^ε),mul_add ((common q j:ℝ)^4),mul_div_assoc _ ((N:ℝ)^(7/2:ℝ))]
  have h₀ : 0 ≤ K := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hg))
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hg (by decide)) (by positivity))

end
end
end Cubics
