module

public import CubicDivisors.EnergyBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balance of the three energy terms on the exchange scale -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

variable {H P H₁ Q n g K ε X R L Y δ : ℝ} {M V J i k m : ℕ} {l : ℤ}

def ratio (H P Q : ℝ) := (H^3+Q)/P^4

theorem ratio_nonneg (hH : 0 ≤ H) (hQ : 0 ≤ Q) (P : ℝ) : 0 ≤ ratio H P Q :=
  div_nonneg (by positivity) (by positivity)

theorem ratio_min (hp : 0 < P) (hH : P ≤ H) (hQ : 0 ≤ Q) :
    1/P ≤ ratio H P Q := by
  have he := pow_le_pow_left₀ hp.le hH 3
  apply le_trans (b := P^3/P^4)
  · exact le_of_eq (by field_simp)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem ratio_bounds (hp : 0 < P) (hH : P ≤ H) (hQ : P ≤ Q) (hn : P ≤ n) :
    √Q ≤ n^2*√(ratio H P Q) ∧ 1 ≤ √n*√(ratio H P Q) ∧
      1 ≤ √Q*√(ratio H P Q) := by
  have hQ' := hp.trans_le hQ
  have hn' := hp.trans_le hn
  have hH' := hp.trans_le hH
  have hr := ratio_min hp hH hQ'.le
  have hmin (x : ℝ) (hx : P ≤ x) : 1 ≤ √x*√(ratio H P Q) := by
    have hh := (one_div_le_one_div_of_le hp hx).trans hr
    rw [div_le_iff₀ (hp.trans_le hx),mul_comm] at hh
    rw [←sqrt_mul (hp.trans_le hx).le]
    exact one_le_sqrt.mpr hh
  refine ⟨?_,hmin _ hn,hmin _ hQ⟩
  have he : Q ≤ ratio H P Q * P^4 := by
    rw [ratio,div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have he' := sqrt_le_sqrt he
  rw [sqrt_mul (ratio_nonneg hH'.le hQ'.le P),show P^4 = (P^2)^2 by ring,
    sqrt_sq (by positivity),mul_comm] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hn 2) (by positivity))

theorem exchange_normalize (hn : 0 < n) (hQ : 0 < Q) (hK : 1 ≤ K) (hg : 1 ≤ g)
    (hu : √Q ≤ n^2*√R) (hv : 1 ≤ √n*√R) (hw : 1 ≤ √Q*√R) :
    √Q * (K * (n^2 + g*(n^3*√n)/√Q) + g*n^4/Q) ≤ 3*K*g*n^4*√R := by
  have hg' : 0 < g := by linarith
  have hK' : 0 < K := by linarith
  have hu' := mul_le_mul hu (le_mul_of_one_le_right (show 0 ≤ K*n^2 by positivity) hg)
    (by positivity) (by positivity)
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ K*g*n^3*√n by positivity)
  have hw' : 1 / √Q ≤ √R := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hw'' := mul_le_mul hw' (le_mul_of_one_le_left (show 0 ≤ g*n^4 by positivity) hK)
    (by positivity) (by positivity)
  have he : √Q * (K * (n^2 + g*(n^3*√n)/√Q) + g*n^4/Q) =
      √Q*(K*n^2)+K*g*n^3*√n+1/√Q*(g*n^4) := by
    have hs := Real.sq_sqrt hQ.le
    field_simp
    linear_combination n^2*g*hs
  rw [he]
  have hv'' : K*g*n^3*√n ≤ K*g*n^4*√R := by
    refine hv'.trans_eq ?_ |>.trans' (le_of_eq (mul_one _).symm)
    rw [←mul_assoc, mul_assoc (K*g*n^3),←sq,sq_sqrt hn.le]
    ring
  linear_combination hu' + hv'' + hw''

theorem scale_eighth {E : ℝ} (hE : 0 ≤ E) (hn : 0 < n) (hQ : 0 < Q)
    (hK : 1 ≤ K) (hg : 1 ≤ g) (hr : 0 ≤ R)
    (he : √Q * E ≤ 3*K*g*n^4*√R) :
    n^8*g*Q*E^2 ≤ (2*K*g*n^2*R^(1/8:ℝ))^8 := by
  have hg' : 0 < g := by linarith
  have hc : 9*K^2*g^3 ≤ (2*K*g)^8 := by
    rw [mul_pow,mul_pow]
    have hi := pow_le_pow_right₀ hK (show (2:ℕ) ≤ 8 by decide)
    exact mul_le_mul (mul_le_mul (by norm_num) hi (by positivity) (by positivity))
      (pow_le_pow_right₀ hg (by decide)) (by positivity) (by positivity)
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_sqrt hQ.le,mul_pow,sq_sqrt hr] at he'
  have hu := mul_le_mul_of_nonneg_left he' (show 0 ≤ n^8*g by positivity)
  have hv := mul_le_mul_of_nonneg_right hc (show 0 ≤ n^16*R by positivity)
  rw [mul_pow (2*K*g*n^2),mul_pow (2*K*g),show (1/8:ℝ) = ((↑(8:ℕ):ℝ)⁻¹) by norm_num,
    rpow_inv_natCast_pow hr (by decide)]
  linear_combination hu + hv

end
end
end Cubics
