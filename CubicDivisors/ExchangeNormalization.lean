module

public import CubicDivisors.ExchangeLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taking the square root with two separate contributions -/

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

theorem combined_loss {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hH : 1 ≤ H) (hε : 0 < ε) (hq : (q:ℝ) ≤ H^4)
    (hu : (digits M:ℝ) * harmonicGCD q (shifts P M) ≤
      T * H^(ε/5)* H^(ε/5)* q^(ε/5)) :
    (digits M:ℝ)*(A*q^(ε/5))*harmonicGCD q (shifts P M) ≤ A*T*(H^ε)^2 := by
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ A*q^(ε/5) by positivity)
  have hi := mul_le_mul_of_nonneg_left (powers hH hq hε) (mul_nonneg hA hT)
  linear_combination he + hi

theorem enlarge_interval {m g v U A : ℝ} (hc : 0 < C) (hP : 0 < P) (hh : 0 < H₁)
    (hm : 0 ≤ m) (hM : m ≤ C*H₁) (hv : 0 ≤ v) (hr : 0 ≤ R) (hA : 0 ≤ A)
    (hU : U ≤ A*g^2) :
    4*P^2*(2*P*m+16*U*R*m^2*v) ≤
      (P*H₁)^2*(8*C*(P/H₁)+64*C^2*A*g^2*(v*R)) := by
  have he := mul_le_mul_of_nonneg_right hU (sq_nonneg m)
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hM 2)
    (mul_nonneg hA (sq_nonneg g))
  have hu := mul_le_mul_of_nonneg_right (he.trans hi)
    (show 0 ≤ 16*R*v by positivity)
  have hd := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*P by positivity)
  have hl := mul_le_mul_of_nonneg_left (add_le_add hd hu) (show 0 ≤ 4*P^2 by positivity)
  calc
    _ = 4*P^2*(2*P*m+U*m^2*(16*R*v)) := by ring
    _ ≤ _ := hl
    _ = _ := by field_simp; ring

theorem root_ratio {v : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ R) :
    (√v * R^(1/16:ℝ))^2 = v * R^(1/8:ℝ) := by
  rw [mul_pow,sq_sqrt hv,←rpow_mul_natCast hr]
  norm_num

theorem two_costs {d e x y g : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 1 ≤ g)
    (hk : d ≤ K^2) (hk' : e ≤ K^2) :
    d*x^2 + e*g^2*y^2 ≤ (K*g*(x+y))^2 := by
  have hd' := hk.trans (le_mul_of_one_le_right (sq_nonneg K) (one_le_pow₀ (n:=2) hg))
  have hi := mul_le_mul_of_nonneg_right hd' (sq_nonneg x)
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (sq_nonneg g))
    (sq_nonneg y)
  have hu : 0 ≤ 2*K^2*g^2*x*y := by positivity
  linear_combination hi + hj + hu

theorem normalize_square {m g v U A Z : ℝ} (hc : 0 < C) (hP : 0 < P) (hh : 0 < H₁)
    (hm : 0 ≤ m) (hM : m ≤ C*H₁) (hv : 0 ≤ v) (hr : 0 ≤ R) (hA : 0 ≤ A)
    (hU : U ≤ A*g^2) (hg : 1 ≤ g)
    (hk : 1 ≤ K) (hk₁ : 8*C ≤ K^2) (hk₂ : 64*C^2*A ≤ K^2)
    (h : Z^2 ≤ 4*P^2*(2*P*m+16*U*R^(1/8:ℝ)*m^2*v)) :
    Z ≤ K*g*P*H₁*(√(P/H₁)+√v*R^(1/16:ℝ)) := by
  have he := h.trans (enlarge_interval hc hP hh hm hM hv (by positivity) hA hU)
  have ht := two_costs (sqrt_nonneg (P/H₁)) (show 0 ≤ √v*R^(1/16:ℝ) by positivity)
    hg hk₁ hk₂
  rw [root_ratio hv hr,sq_sqrt (by positivity)] at ht
  have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg (P*H₁))
  have hk' : 0 < K := by linarith
  have hg' : 0 < g := by linarith
  exact le_of_sq_le_sq ((he.trans hu).trans_eq (by ring)) (by positivity)

end Exchange

end
end
end Cubics
