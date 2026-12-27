module

public import CubicDivisors.SupplyMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite dyadic averages and rules for lower limits -/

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

def Lower (f : ℝ → ℝ) (a : ℝ) := ∀ b < a, ∀ᶠ X in atTop, b < f X

variable {f g : ℝ → ℝ} {w u : ℕ → ℝ}

theorem Lower.of_limit (h : Tendsto f atTop (𝓝 a)) : Lower f a :=
  fun _ hb => h.eventually (lt_mem_nhds hb)

theorem Lower.mono (h : Lower f a) (hle : f ≤ᶠ[atTop] g) : Lower g a := by
  intro t ht
  filter_upwards [h t ht,hle] with X hx hX
  exact hx.trans_le hX

theorem Lower.weaken (h : Lower f a) (hle : b ≤ a) : Lower f b :=
  fun t ht => h t (ht.trans_le hle)

theorem Lower.add (hf : Lower f a) (hg : Lower g b) :
    Lower (fun X => f X + g X) (a+b) := by
  intro t ht
  filter_upwards [hf ((a-b+t)/2) (by linarith),hg ((b-a+t)/2) (by linarith)] with X hx hy
  linarith

theorem Lower.sub_limit (hf : Lower f a) (hg : Tendsto g atTop (𝓝 b)) :
    Lower (fun X => f X - g X) (a-b) := by
  simpa only [sub_eq_add_neg,Pi.neg_apply] using hf.add (of_limit hg.neg)

theorem average_mono (h : ∀ n ∈ dyad X, w n ≤ u n) : average X w ≤ average X u :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem average_add (X : ℝ) (w u : ℕ → ℝ) :
    average X (fun n => w n + u n) = average X w + average X u := by
  rw [average,average,average,sum_add_distrib,add_div]

theorem average_sub (X : ℝ) (w u : ℕ → ℝ) :
    average X (fun n => w n - u n) = average X w - average X u := by
  rw [average,average,average,sum_sub_distrib,sub_div]

theorem average_mul (X c : ℝ) (w : ℕ → ℝ) :
    average X (fun n => c * w n) = c * average X w := by
  rw [average,average,← mul_sum,mul_div_assoc]

theorem average_const (h : 0 < (dyad X).card) (c : ℝ) :
    average X (fun _ => c) = c := by
  rw [average,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end Mass

end
end
end Cubics
