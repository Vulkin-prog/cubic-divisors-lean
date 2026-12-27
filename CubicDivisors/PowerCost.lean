module

public import CubicDivisors.PrimeLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the higher powers without a moving exceptional set -/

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

def RootCap (F : ℤ[X]) (R : ℝ) :=
  ∀ ⦃p j : ℕ⦄, p.Prime → 0 < j → (rho F (p^j):ℝ) ≤ R

theorem root_cap (hf : Cubic F) : ∃ R : ℝ, 0 ≤ R ∧ RootCap F R := by
  obtain ⟨K,hK⟩ := hf.local_bound.powers
  refine ⟨K,Nat.cast_nonneg _,fun p j hp hj => ?_⟩
  let _ : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← res_count]
  exact_mod_cast hK hp hj

theorem reciprocal_tail (hp : Nat.Prime p) (k : ℕ) :
    ∑ j ∈ range k, (1:ℝ)/(p:ℝ)^(j+1+1) ≤ 2/(p:ℝ)^2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 0 < (p:ℝ) := by linarith
  induction k with
  | zero => simp;positivity
  | succ k ih =>
    rw [sum_range_succ']
    calc
      _ = (∑ j ∈ range k, (1:ℝ)/(p:ℝ)^(j+1+1)) / p + 1/(p:ℝ)^2 := by
        rw [sum_div]
        congr 1
        exact sum_congr rfl fun j _ => by rw [pow_succ,← div_div]
      _ ≤ 2/(p:ℝ)^2 / p + 1/(p:ℝ)^2 :=
        add_le_add_left (div_le_div_of_nonneg_right ih hs.le) _
      _ ≤ _ := by
        field_simp
        linarith

theorem count_power (hx : 0 ≤ X) (h : RootCap F R) (hp : Nat.Prime p) (hj : 0 < j) :
    ((hits F X (p^j)).card:ℝ) ≤ (X*R) * (1/(p:ℝ)^j) + R := by
  have he := (le_abs_self _).trans (error_le F hx (pow_pos hp.pos j))
  have hr := h hp hj
  rw [error,density,Nat.cast_pow] at he
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr
    (by positivity : 0 ≤ (p:ℝ)^j)) hx
  rw [show (X*R) * (1/(p:ℝ)^j) = X * (R/(p:ℝ)^j) by ring]
  linarith

theorem sum_tail (hx : 0 ≤ X) (hr : 0 ≤ R) (h : RootCap F R)
    (hp : Nat.Prime p) (k : ℕ) :
    ∑ j ∈ range k, ((hits F X (p^(j+1+1))).card:ℝ) ≤
      X*R * (2/(p:ℝ)^2) + k*R := by
  apply (sum_le_sum (s:=range k) (fun j _ => count_power hx h hp
    (show 0 < j+1+1 by omega))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (reciprocal_tail hp k) (by positivity)) _

theorem first_error (hx : 0 ≤ X) (h : RootCap F R) (hp : Nat.Prime p) :
    |((hits F X p).card:ℝ) - X*density F p| ≤ R := by
  apply (error_le F hx hp.pos).trans
  simpa only [pow_one] using h hp (by decide : 0 < 1)

theorem one_prime (hx : 1 < X) (hc : 2 ≤ C) (h : Scaled F X C)
    (hr : 0 ≤ R) (hb : RootCap F R) (hp : p ∈ primes (C*X)) :
    |(∑ n ∈ dyad X, portion (C*X) (value F n) p) - X * atom F (C*X) p| ≤
      (2*X*R/log (C*X)) * (log p / (p:ℝ)^2) + 4*R := by
  have hx' : 0 ≤ X := by linarith
  have hz := hx.trans_le (le_mul_of_one_le_left hx' (by linarith : 1 ≤ C))
  have hpp := (mem_primes.mp hp).1
  let k := levels (C*X) p
  let U := ∑ j ∈ range k, ((hits F X (p^(j+1+1))).card:ℝ)
  let E := ((hits F X p).card:ℝ) - X*density F p
  have he : |E| ≤ R := first_error hx' hb hpp
  have hu : U ≤ X*R * (2/(p:ℝ)^2) + k*R := sum_tail hx' hr hb hpp k
  have ht := (mass_pos hz hpp).le
  have huv : 0 ≤ U := by unfold U;positivity
  have heq : (∑ n ∈ dyad X, portion (C*X) (value F n) p) - X * atom F (C*X) p =
      (U + E) * mass (C*X) p := by
    rw [sum_portions hx hc h hpp,sum_range_succ',pow_one,atom]
    unfold U k E
    ring
  rw [heq,abs_mul,abs_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_right ((abs_add_le ..).trans
    (add_le_add ((abs_of_nonneg huv).trans_le hu) he)) ht).trans
  have h₁ := mul_le_mul_of_nonneg_right (levels_cost hz hpp) hr
  have h₂ := mul_le_mul_of_nonneg_right (mass_le_one hz hp) hr
  change (k:ℝ) * mass (C*X) p * R ≤ _ at h₁
  rw [show (2*X*R/log (C*X)) * (log p / (p:ℝ)^2) =
    X*R * (2/(p:ℝ)^2) * mass (C*X) p by unfold mass;ring]
  linarith

end Mass

end
end
end Cubics
