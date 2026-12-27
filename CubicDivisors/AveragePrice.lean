module

public import CubicDivisors.SampledModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimates for one-sided averages with complex weights -/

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

theorem SignalBound.smooth (ht : SignalBound S u f C B L r)
    (hs : Smoothing H B L δ r j) (w : ℤ) :
    ‖∑ i ∈ S, u i * smoothed r j w (gridPoint r (f i))‖ ≤ 38*C*δ*(1+log H) := by
  have ht' := ht.nonneg
  have hd := hs.width
  have he : ∑ i ∈ S, u i * smoothed r j w (gridPoint r (f i)) =
      ∑ h ∈ modes r, coeff r h * window r j w h * signal S u (gridPoint r ∘ f) h := by
    simp only [smoothed,signal,Function.comp_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun h hh => ht.sample hs hh w)).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (signed_harmonic hs.high hs.top)
    (by positivity : 0 ≤ 19*C*δ)).trans_eq (by ring)

theorem real_price {v : ι → ℂ}
    (h₁ : ‖∑ i ∈ S, u i * v i‖ ≤ C) (h₂ : ‖∑ i ∈ S, conj (u i) * v i‖ ≤ C) :
    ‖∑ i ∈ S, u i * (v i).re‖ ≤ C := by
  have he : ∑ i ∈ S, u i * (v i).re =
      ((∑ i ∈ S, u i * v i) + conj (∑ i ∈ S, conj (u i) * v i))/2 := by
    rw [map_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,starRingEnd_self_apply,Complex.re_eq_add_conj]
    ring
  rw [he,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (norm_add_le ..).trans (by rw [Complex.norm_conj];linarith)

theorem average_price (ht : SignalBound S u f C B L r)
    (ht' : SignalBound S (fun i => conj (u i)) f C B L r)
    (hs : Smoothing H B L δ r j) (w : ℤ) :
    ‖∑ i ∈ S, u i * average r j w (f i)‖ ≤ 38*C*δ*(1+log H) :=
  real_price (v:=fun i => smoothed r j w (gridPoint r (f i))) (ht.smooth hs w) (ht'.smooth hs w)

theorem average_sum (ht : SignalBound S (fun _ => 1) f C B L r)
    (hs : Smoothing H B L δ r j) (w : ℤ) :
    |∑ i ∈ S, average r j w (f i)| ≤ 38*C*δ*(1+log H) := by
  have he := average_price ht (by simpa) hs w
  simp only [one_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

end Interval

end
end
end Cubics
