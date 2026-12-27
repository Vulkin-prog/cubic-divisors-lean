module

public import CubicDivisors.PowerCost
public import CubicDivisors.UniformSelections
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean logarithmic mass including all multiplicities -/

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

def average (X : ℝ) (g : ℕ → ℝ) := (∑ n ∈ dyad X, g n) / (dyad X).card
def meanScale (F : ℤ[X]) (X Z : ℝ) := (∑ n ∈ dyad X, supply Z (value F n)) / X

theorem mean_cost (hx : 1 < X) (hc : 2 ≤ C) (h : Scaled F X C)
    (hr : 0 ≤ R) (hb : RootCap F R)
    (hπ : ((primes (C*X)).card:ℝ) ≤ (log 4 + 1) * (C*X) / log (C*X)) :
    |meanScale F X (C*X) - ∑ p ∈ primes (C*X), atom F (C*X) p| ≤
      (2*R*squareBudget + 4*R*(log 4+1)*C)/log (C*X) := by
  have hx' : 0 < X := by linarith
  have hz := hx.trans_le (le_mul_of_one_le_left hx'.le (by linarith : 1 ≤ C))
  have hl := log_pos hz
  rw [meanScale,div_sub' hx'.ne',abs_div,abs_of_pos hx',div_le_iff₀ hx']
  simp only [supply]
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun p hp => one_prime hx hc h hr hb hp)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hs : ∑ p ∈ primes (C*X), log p / (p:ℝ)^2 ≤ squareBudget := square_bound _
  apply (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*X*R/log (C*X)))
    (mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ 4*R))).trans
  exact le_of_eq (by ring)

theorem mean_scale_limit (hf : Cubic F) (hc : 2 ≤ C) (h : ∀ᶠ X in atTop, Scaled F X C) :
    Tendsto (fun X => meanScale F X (C*X)) atTop (𝓝 1) := by
  obtain ⟨R,hr,hb⟩ := root_cap hf
  let K := 2*R*squareBudget + 4*R*(log 4+1)*C
  have ht : Tendsto (fun X : ℝ => C*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0 < C)
  have he := (tendsto_log_atTop.comp ht).const_div_atTop K
  have hp := (full_limit hf).comp ht
  have hlo := hp.sub he
  have hhi := hp.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hb' : ∀ᶠ X in atTop, |meanScale F X (C*X) - ∑ p ∈ primes (C*X), atom F (C*X) p| ≤
      K/log (C*X) := by
    filter_upwards [h,eventually_gt_atTop (1:ℝ),
      ht.eventually (Chebyshev.eventually_primeCounting_le one_pos)] with X hX hx hπ
    exact mean_cost hx hc hX hr hb (by rw [primes,Nat.primesLE_card_eq_primeCounting];exact hπ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hb'] with X hX
    simp only [Function.comp_apply]
    linarith [(abs_le.mp hX).1]
  · filter_upwards [hb'] with X hX
    simp only [Function.comp_apply]
    linarith [(abs_le.mp hX).2]

theorem supply_limit (hf : Cubic F) (hc : 2 ≤ C) (h : ∀ᶠ X in atTop, Scaled F X C) :
    Tendsto (fun X => average X fun n => supply (C*X) (value F n)) atTop (𝓝 1) := by
  have ht := (mean_scale_limit hf hc h).div interval_ratio one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  change meanScale F X (C*X) / (((dyad X).card:ℝ) / X) = _
  rw [meanScale,average,div_div_div_cancel_right₀ hx.ne']

end Mass

end
end
end Cubics
