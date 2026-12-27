module

public import CubicDivisors.AverageTools
public import CubicDivisors.LargestFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dyadic event and its relation to the deficit -/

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

variable {c : ℝ}

def qualifies (F : ℤ[X]) (c : ℝ) (n : ℕ) :=
  (n:ℝ)^(1+c) < (greatest (value F n):ℝ)

def successes (F : ℤ[X]) (X c : ℝ) := (dyad X).filter (qualifies F c)
def proportion (F : ℤ[X]) (X c : ℝ) := ((successes F X c).card:ℝ) / (dyad X).card
def relative (F : ℤ[X]) (X c : ℝ) := ((successes F X c).card:ℝ) / X
def gap (C X : ℝ) := log (2*C^3) / log (C*X)
def surplus (Z : ℝ) (m : ℕ) := max (supply Z m - 1) 0
def deficit (Z : ℝ) (m : ℕ) := max (1 - supply Z m) 0

theorem portions_gap (hc : 2 ≤ C) (hx : 1 < X) : 0 ≤ gap C X := by
  have hh : 1 ≤ C := by linarith
  have h₁ := one_le_pow₀ hh (n:=3)
  exact div_nonneg (log_nonneg (by linarith : 1 ≤ 2*C^3))
    (log_nonneg (one_le_mul_of_one_le_of_one_le hh hx.le))

theorem gap_limit (hc : 2 ≤ C) : Tendsto (gap C) atTop (𝓝 0) :=
  (tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop (by linarith : 0 < C))).const_div_atTop _

theorem deficit_event (hc : 2 ≤ C) (hx : 1 < X) (h : Scaled F X C)
    (ht : 0 ≤ c) (hn : n ∈ dyad X) :
    deficit (C*X) (value F n) ≤ 2*c + gap C X +
      (1-2*c) * (if qualifies F c n then (1:ℝ) else 0) := by
  have hx' : 0 ≤ X := by linarith
  have hz := hx.trans_le (le_mul_of_one_le_left hx' (by linarith : 1 ≤ C))
  have hg := portions_gap hc hx
  split
  · have hh := supply_nonneg hz (value F n)
    exact max_le (by linarith) (by linarith)
  next hh =>
    obtain ⟨hne,hu,hl⟩ := h n hn
    have hu' := ((dyad_iff hx').mp hn).2.trans (mul_le_mul_of_nonneg_right hc hx')
    have he := (le_of_not_gt (show ¬(n:ℝ)^(1+c) < (greatest (value F n):ℝ) from hh)).trans
      (rpow_le_rpow (by positivity) hu' (by positivity))
    rw [mul_zero,add_zero]
    exact deficit_le hz hne hu (normalized_lower hc hx hne hl) hg ht he

theorem deficit_mean (hc : 2 ≤ C) (hx : 1 < X) (h : Scaled F X C)
    (ht : 0 ≤ c) (hX : 0 < (dyad X).card) :
    average X (fun n => deficit (C*X) (value F n)) ≤
      2*c + gap C X + (1-2*c) * proportion F X c := by
  apply (average_mono (fun n hn => deficit_event hc hx h ht hn)).trans
  rw [average_add,average_const hX,average_mul,average,sum_boole,proportion,successes]

theorem surplus_sub (F : ℤ[X]) (C : ℝ) (hX : 0 < (dyad X).card) :
    average X (fun n => surplus (C*X) (value F n)) -
      average X (fun n => supply (C*X) (value F n)) + 1 =
    average X (fun n => deficit (C*X) (value F n)) := by
  rw [← average_sub,← average_const hX 1,← average_add]
  unfold average
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold surplus deficit
  grind

end Mass

end
end
end Cubics
