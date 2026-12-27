module

public import CubicDivisors.SmoothingPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation on the finite grid at the frequency under consideration -/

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

def signal (S : Finset ι) (u : ι → ℂ) (f : ι → ℝ) (h : ℤ) :=
  ∑ i ∈ S, u i * Separation.wave ((h:ℝ)*f i)

structure SignalBound (S : Finset ι) (u : ι → ℂ) (f : ι → ℝ) (C B L : ℝ) (r : ℕ) : Prop where
  count : (S.card:ℝ) ≤ C
  bound : ∀ i ∈ S, ‖u i‖ ≤ 1
  signal_le : ∀ h ∈ modes r, ‖signal S u f h‖ ≤ C*B*√(1+|(h:ℝ)| *L)

namespace SignalBound
variable (ht : SignalBound S u f C B L r)
include ht

theorem nonneg : 0 ≤ C := le_trans (Nat.cast_nonneg S.card) ht.count

theorem sample_error (h : ℤ) :
    ‖signal S u (gridPoint r ∘ f) h - signal S u f h‖ ≤ C*(8*|(h:ℝ)|/mesh r) := by
  rw [signal,signal,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun _ => 8*|(h:ℝ)|/mesh r) ?_).trans ?_)
  · intro i hi
    rw [← mul_sub,norm_mul,Function.comp_apply]
    refine (mul_le_of_le_one_left (norm_nonneg _) (ht.bound i hi)).trans
      ((wave_lipschitz ..).trans ?_)
    rw [← mul_sub,abs_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (round_error r (f i)) (by positivity : 0 ≤ 8*|(h:ℝ)|)).trans_eq
      (by ring)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.count (by positivity)

theorem sample (hs : Smoothing H B L δ r j) (hh : h ∈ modes r) (w : ℤ) :
    ‖coeff r h * window r j w h * signal S u (gridPoint r ∘ f) h‖ ≤
      (19*C*δ) * |(h:ℝ)|⁻¹ := by
  have hc := ht.nonneg
  have hd := hs.width
  have he := (norm_le_norm_sub_add (signal S u (gridPoint r ∘ f) h) (signal S u f h)).trans
    (add_le_add (ht.sample_error h) (ht.signal_le h hh))
  have hg : ‖window r j w h‖ * ‖signal S u (gridPoint r ∘ f) h‖ ≤ 19*C*δ := by
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hs.precision hh w) hc,
      mul_le_mul_of_nonneg_left (hs.weighted hh w) hc]
  rw [norm_mul,norm_mul,mul_assoc]
  exact (mul_le_mul (coeff_bound hh) hg (by positivity) (by positivity)).trans_eq (by ring)

end SignalBound

end Interval

end
end
end Cubics
