module

public import CubicDivisors.HarmonicLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform absorption of the divisor and both logarithmic losses -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Exchange

variable {q : ℕ} {a : ZMod q}

variable {s i p e V c x y r z M u v : ℕ} {l B : ℤ} {P H H₁ K C δ R ε : ℝ}
variable {W : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℂ}
open scoped ComplexConjugate

def logCost (C δ : ℝ) := (1+1/δ+1/δ/log 2)*(4*C)^δ

theorem log_cost_pos (hc : 1 ≤ C) (hδ : 0 < δ) : 0 < logCost C δ := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc' : 0 < C := by linarith
  unfold logCost
  positivity

theorem log_cost (hc : 1 ≤ C) (hδ : 0 < δ) (hH : 1 ≤ H) :
    1+log (4*C*H) ≤ logCost C δ * H^δ ∧
    1+log (4*C*H)/log 2 ≤ logCost C δ * H^δ := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc' : 0 < C := by linarith
  have hH' : 0 < H := by linarith
  have hx : 1 ≤ 4*C*H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  have he := log_le_rpow_div (by positivity : 0 ≤ 4*C*H) hδ
  have hi := one_le_rpow hx hδ.le
  rw [logCost,mul_assoc (1+1/δ+1/δ/log 2),←mul_rpow (by positivity) (by positivity)]
  have he' := div_le_div_of_nonneg_right he hp.le
  have hb : 0 ≤ (4*C*H)^δ/δ := by positivity
  have hb' : 0 ≤ (4*C*H)^δ/δ/log 2 := by positivity
  constructor
  · linear_combination he + hi + hb'
  linear_combination he' + hi + hb

theorem base_scale (hc : 1 ≤ C) (hH : 1 ≤ H) (hM : (M:ℝ) ≤ C*H) :
    1 ≤ 4*C*H ∧ 4*(M:ℝ) ≤ 4*C*H ∧ (M:ℝ) ≤ 4*C*H := by
  have he := one_le_mul_of_one_le_of_one_le hc hH
  exact ⟨by linarith,by linarith,by linarith⟩

theorem costs (hc : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (H P : ℝ) (M q : ℕ),
      1 ≤ H → 1 ≤ P → (M:ℝ) ≤ C*H → 0 < q →
      (digits M:ℝ) * harmonicGCD q (shifts P M) ≤ K * H^δ * H^δ * q^δ := by
  obtain ⟨D,hD,hd⟩ := PrimeVariance.divisor_bound hδ
  have hd' : 0 < D := by linarith
  have hp := log_cost_pos hc hδ
  refine ⟨logCost C δ * D * logCost C δ,by positivity,?_⟩
  intro H P M q hH hP hM hq
  have hH' : 0 < H := by linarith
  obtain ⟨hs,hu,hu'⟩ := base_scale hc hH hM
  obtain ⟨hl,hl'⟩ := log_cost hc hδ hH
  have hie := (digits_log hs hu).trans hl'
  have hg := (harmonic_bound hq hs hP hu').trans
    (mul_le_mul (hd q hq.ne') hl (by linarith [log_nonneg hs]) (by positivity))
  have hg' : 0 ≤ harmonicGCD q (shifts P M) := by unfold harmonicGCD;positivity
  exact (mul_le_mul hie hg hg' (by positivity)).trans_eq (by ring)

theorem powers (hH : 1 ≤ H) (hq : (q:ℝ) ≤ H^4) (hε : 0 < ε) :
    (q:ℝ)^(ε/5)* (q:ℝ)^(ε/5)*H^(ε/5)*H^(ε/5) ≤ (H^ε)^2 := by
  have hh : 0 < H := by linarith
  have hu := rpow_le_rpow (Nat.cast_nonneg _) hq (by positivity : 0 ≤ ε/5)
  have ht := mul_le_mul hu hu (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ H^(ε/5)*H^(ε/5) by positivity)
  rw [mul_assoc ((q:ℝ)^(ε/5)* (q:ℝ)^(ε/5))]
  refine he.trans_eq ?_
  rw [←rpow_natCast_mul hh.le,←rpow_add hh,←rpow_add hh,←rpow_add hh,←rpow_mul_natCast hh.le]
  congr 1
  push_cast
  ring

end Exchange

end
end
end Cubics
