module

public import CubicDivisors.EnergyBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization of the eighth-power inequality -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

theorem squared_cost {n Q g : ℝ} (hQ : 0 < Q) (hn : 0 < n) :
    n^8 * Q * (n^2 + g * (n^3 * √n) / √Q)^2 ≤
      2 * n^16 * (Q/n^4 + g^2/n) := by
  let a := √Q * n^2
  let b := g * (n^3 * √n)
  have he : √Q * (n^2 + g * (n^3 * √n) / √Q) = a + b := by
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  have ha : a^2 = Q*n^4 := by unfold a;rw [mul_pow,sq_sqrt hQ.le,←pow_mul]
  have hb : b^2 = g^2*n^7 := by
    unfold b
    rw [mul_pow,mul_pow,sq_sqrt hn.le]
    ring
  calc
    _ = n^8 * (a + b)^2 := by rw [←he,mul_pow,sq_sqrt hQ.le,mul_assoc]
    _ ≤ n^8 * (2*(a^2+b^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a-b)]) (by positivity)
    _ = _ := by rw [ha,hb]; field_simp

theorem eighth_root {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (h : r^8 ≤ x) :
    r ≤ x^(1/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ hr (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
  rw [show (1/8:ℝ) = ((↑(8:ℕ):ℝ)⁻¹) by norm_num,rpow_inv_natCast_pow hx (by decide)]
  exact h

theorem eighth_scale {g k ε Q n : ℝ} (hQ : 0 < Q) (hn : 0 < n) (hk : 1 ≤ k) :
    n^8 * Q * (k*Q^(ε*4) * (n^2 + g * (n^3 * √n) / √Q))^2 ≤
      (2*k*Q^ε*n^2*(Q/n^4+g^2/n)^(1/8:ℝ))^8 := by
  have he : Q^(ε*4) = (Q^ε)^4 := by
    simpa using rpow_mul_natCast hQ.le ε 4
  have hi : ((Q/n^4+g^2/n)^(1/8:ℝ))^8 = (Q/n^4+g^2/n) := by
    rw [show (1/8:ℝ) = ((↑(8:ℕ):ℝ)⁻¹) by norm_num,rpow_inv_natCast_pow
      (by positivity) (by decide)]
  have hc : k^2*2 ≤ (2*k)^8 := by
    have hu := pow_le_pow_right₀ hk (show (2:ℕ) ≤ 8 by decide)
    rw [mul_pow]
    nlinarith only [hu,sq_nonneg k]
  rw [he,mul_pow (2*k*Q^ε*n^2),hi]
  calc
    _ = ((Q^ε)^8 * k^2) * (n^8 * Q * (n^2 + g * (n^3 * √n) / √Q)^2) := by ring
    _ ≤ ((Q^ε)^8 * k^2) * (2 * n^16 * (Q/n^4+g^2/n)) :=
      mul_le_mul_of_nonneg_left (squared_cost hQ hn) (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤
        (Q^ε)^8*n^16*(Q/n^4+g^2/n) by positivity)
      linear_combination hh

theorem compare_gcd {g Q n : ℝ} (hQ : 0 ≤ Q) (hn : 0 ≤ n) (hg : 1 ≤ g) :
    (Q/n^4+g^2/n)^(1/8:ℝ) ≤ g*(Q/n^4+1/n)^(1/8:ℝ) := by
  have hg' : 0 < g := by linarith
  have h := pow_le_pow_right₀ hg (show (2:ℕ) ≤ 8 by decide)
  have he : Q/n^4+g^2/n ≤ g^8 * (Q/n^4+1/n) := by
    rw [mul_add,←mul_div_assoc _ (1:ℝ),mul_one]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hg))
      (div_le_div_of_nonneg_right h hn)
  apply (rpow_le_rpow (by positivity) he (by positivity : 0 ≤ (1/8:ℝ))).trans_eq
  rw [mul_rpow (by positivity) (by positivity),←rpow_natCast_mul hg'.le]
  norm_num

end
end
end Cubics
