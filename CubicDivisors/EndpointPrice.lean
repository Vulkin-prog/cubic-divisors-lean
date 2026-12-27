module

public import CubicDivisors.AveragePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite estimate for moving endpoints in terms of exponential tests -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open scoped ComplexConjugate

variable {ι : Type*} {S : Finset ι} {u : ι → ℂ} {f g : ι → ℝ}

theorem sandwich (hs : Smoothing H B L δ r j) (x : ℝ) :
    |centre r x - average r j 1 x| ≤
      average r j (1-j) x - average r j 1 x + 6*δ := by
  have hf := forward hs.positive r x
  have hb := backward hs.positive r x
  exact abs_le.mpr ⟨by linarith [hs.short],by linarith [hs.short,hs.width]⟩

theorem sandwich_sum (hs : Smoothing H B L δ r j)
    (ht : SignalBound S (fun _ => 1) f C B L r) :
    ∑ i ∈ S, |centre r (f i) - average r j 1 (f i)| ≤ 82*C*δ*(1+log H) := by
  refine (sum_le_sum (fun i (_ : i ∈ S) => sandwich hs (f i))).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hc := ht.nonneg
  have hd := hs.width
  have h₀ := log_nonneg hs.high
  have hu : (S.card:ℝ)*(6*δ) ≤ C*(6*δ)*(1+log H) :=
    (mul_le_mul_of_nonneg_right ht.count (by positivity : 0 ≤ 6*δ)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right h₀))
  linarith only [hu,(abs_le.mp (average_sum ht hs (1-j))).2,(abs_le.mp (average_sum ht hs 1)).1]

theorem endpoint (hs : Smoothing H B L δ r j)
    (ht : SignalBound S u f C B L r) (ht' : SignalBound S (fun i => conj (u i)) f C B L r)
    (ht₀ : SignalBound S (fun _ => 1) f C B L r) :
    ‖∑ i ∈ S, u i * centre r (f i)‖ ≤ 120*C*δ*(1+log H) := by
  refine (norm_le_norm_sub_add _ (∑ i ∈ S, u i * average r j 1 (f i))).trans
    ((add_le_add (b:=82*C*δ*(1+log H)) ?_ (average_price ht ht' hs 1)).trans_eq ?_)
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (sandwich_sum hs ht₀))
    intro i hi
    rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (ht.bound i hi)
  · ring

def deviation (S : Finset ι) (u : ι → ℂ) (f g : ι → ℝ) :=
  ∑ i ∈ S, u i * Complex.ofReal (Int.fract (f i) - Int.fract (g i))

def EndpointTests (S : Finset ι) (u : ι → ℂ) (f : ι → ℝ) (C B L : ℝ) (r : ℕ) :=
  SignalBound S u f C B L r ∧ SignalBound S (fun i => conj (u i)) f C B L r ∧
  SignalBound S (fun _ => 1) f C B L r

theorem discrepancy (hs : Smoothing H B L δ r j)
    (hf : EndpointTests S u f C B L r) (hg : EndpointTests S u g C B L r) :
    ‖deviation S u f g‖ ≤ 240*C*δ*(1+log H) := by
  have he : deviation S u f g = (∑ i ∈ S, u i * centre r (f i)) -
      ∑ i ∈ S, u i * centre r (g i) := by
    rw [deviation,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub,← Complex.ofReal_sub,centre,centre,
      sub_sub_sub_cancel_right]
  rw [he]
  exact (norm_sub_le ..).trans ((add_le_add (endpoint hs hf.1 hf.2.1 hf.2.2)
    (endpoint hs hg.1 hg.2.1 hg.2.2)).trans_eq (by ring))

end Interval

end
end
end Cubics
