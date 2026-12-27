module

public import CubicDivisors.ErrorRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Monotone expressions for the two terms in the interval cost -/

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

def rate (r s : ℝ) := max ((5*r+9*s)/6) ((17*r+12*s)/16)
def liftRate (r s : ℝ) := (2*rate r s + 1)/3

theorem first_power (hh : 0 < H) (hp : 0 < P) :
    (H^3*P*√(P/H))^6 = (H^3)^5 * P^9 := by
  rw [mul_pow,show (6:ℕ) = 2*3 by decide,pow_mul (√(P/H)),sq_sqrt (by positivity)]
  field_simp
  ring

theorem second_power (hh : 0 < H) (hp : 0 < P) :
    (H^3*P*(H^3/P^4)^(1/16:ℝ))^16 = (H^3)^17 * P^12 := by
  rw [mul_pow,← rpow_mul_natCast (by positivity : 0 ≤ H^3/P^4),
    show (1/16:ℝ)*↑(16:ℕ) = 1 by norm_num,rpow_one]
  field_simp

theorem first_bound (hz : 1 < Z) (hh : 0 < H) (hp : 0 < P)
    (hu : H^3 ≤ Z^r) (hv : P ≤ Z^s) :
    H^3*P*√(P/H) ≤ Z^rate r s := by
  have hz' : 0 < Z := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (6:ℕ) ≠ 0 by decide)).mp
  rw [first_power hh hp]
  calc
    _ ≤ (Z^r)^5 * (Z^s)^9 := by gcongr
    _ = (Z^((5*r+9*s)/6))^6 := by
      rw [← rpow_mul_natCast hz'.le,← rpow_mul_natCast hz'.le,← rpow_add hz',
        ← rpow_mul_natCast hz'.le]
      congr 1;push_cast;ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hz.le (le_max_left ..)) _

theorem second_bound (hz : 1 < Z) (hh : 0 < H) (hp : 0 < P)
    (hu : H^3 ≤ Z^r) (hv : P ≤ Z^s) :
    H^3*P*(H^3/P^4)^(1/16:ℝ) ≤ Z^rate r s := by
  have hz' : 0 < Z := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (16:ℕ) ≠ 0 by decide)).mp
  rw [second_power hh hp]
  calc
    _ ≤ (Z^r)^17 * (Z^s)^12 := by gcongr
    _ = (Z^((17*r+12*s)/16))^16 := by
      rw [← rpow_mul_natCast hz'.le,← rpow_mul_natCast hz'.le,← rpow_add hz',
        ← rpow_mul_natCast hz'.le]
      congr 1;push_cast;ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hz.le (le_max_right ..)) _

theorem both_bounds (hz : 1 < Z) (hh : 0 < H) (hp : 0 < P)
    (hu : H^3 ≤ Z^r) (hv : P ≤ Z^s) :
    H^3*P*errorSize H P ≤ 2*Z^rate r s := by
  rw [errorSize,mul_add,two_mul]
  exact add_le_add (first_bound hz hh hp hu hv) (second_bound hz hh hp hu hv)

theorem raised_cost (hz : 1 < Z) (hx : 0 ≤ X) (hx' : X ≤ Z) (hk : 0 < K)
    (hb : 0 ≤ B) (he : K*B ≤ 2*Z^t) :
    (K*B)^(2/3:ℝ)*X^(1/3:ℝ) ≤ 2*Z^((2*t+1)/3) := by
  have hz' : 0 < Z := by linarith
  calc
    _ ≤ (2*Z^t)^(2/3:ℝ)*Z^(1/3:ℝ) := by gcongr
    _ = (2:ℝ)^(2/3:ℝ)*Z^((2*t+1)/3) := by
      rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hz'.le,mul_assoc,← rpow_add hz']
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (show (2:ℝ)^(2/3:ℝ) ≤ 2 by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (2/3:ℝ) ≤ 1)) (by positivity)

theorem rectangle_cost (hz : 1 < Z) (hx : 0 ≤ X) (hx' : X ≤ Z)
    (hh : 0 < H) (hp : 0 < P) (hu : H^3 ≤ Z^r) (hv : P ≤ Z^s) (hr : rate r s < 1) :
    cost (H^3*P) (errorSize H P) X ≤ 4*Z^liftRate r s := by
  have he := both_bounds hz hh hp hu hv
  have h₀ := raised_cost hz hx hx' (by positivity : 0 < H^3*P) (error_nonneg hh.le P) he
  have h₁ := Real.rpow_le_rpow_of_exponent_le hz.le (show rate r s ≤ (2*rate r s + 1)/3 by
    linarith)
  unfold cost liftRate
  linarith

theorem bad_rectangle (hz : 1 < Z) (hh : 0 < H) (hp : 1 ≤ P)
    (hu : H^3 ≤ Z^r) (hv : P ≤ Z^s) (hr : rate r s < 1) (hbad : ¬ (2 ≤ H ∧ P ≤ H)) :
    H^3*P ≤ 4*Z^liftRate r s := by
  have ht : H ≤ 4*P := by by_cases h : 2 ≤ H <;> grind
  have he : 1/2 ≤ √(P/H) := by
    rw [← sq_le_sq₀ (by norm_num) (sqrt_nonneg _),sq_sqrt (by positivity),le_div_iff₀ hh]
    linarith
  have hb := first_bound hz hh (by positivity) hu hv
  have h₁ := Real.rpow_le_rpow_of_exponent_le hz.le
    (show rate r s ≤ liftRate r s by unfold liftRate;linarith)
  have hn : 0 ≤ Z^rate r s := by positivity
  linarith only [hb,h₁,hn,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ H^3*P)]

end Mass

end
end
end Cubics
