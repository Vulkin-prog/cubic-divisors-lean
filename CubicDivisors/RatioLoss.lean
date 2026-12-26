module

public import CubicDivisors.SlowProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The effective cost of lifting a modulus in the exchange estimate -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

variable {a b d l w m q₁ u v : ℝ}

def errorSize (H P : ℝ) := √(P/H)+(H^3/P^4)^(1/16:ℝ)

theorem error_nonneg (hH : 0 ≤ H) (P : ℝ) : 0 ≤ errorSize H P := by
  unfold errorSize;positivity

theorem upper_sixteenth (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : a ≤ b^16*u) :
    a^(1/16:ℝ) ≤ b * u^(1/16:ℝ) := by
  refine (rpow_le_rpow ha h (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
  rw [mul_rpow (by positivity) hu,← rpow_natCast_mul hb,
    show ((16:ℕ):ℝ)*(1/16) = 1 by norm_num,rpow_one]

theorem ratio_lift (hh : 0 < H) (hp : 0 < P) (hg : 1 ≤ G) (hb : 1 ≤ b)
    (hu : 0 ≤ u) (hs : u ≤ G*H^3*b) :
    (ratio H (P/b) u)^(1/16:ℝ) ≤ 2*G*√b * (H^3/P^4)^(1/16:ℝ) := by
  have he : H^3 ≤ G*H^3*b := by
    calc
      _ = 1*H^3*1 := by ring
      _ ≤ _ := by gcongr
  have h₁ : 2*G ≤ (2*G)^16 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2*G) (by decide : 1 ≤ (16:ℕ))
  have h₂ : b^5 ≤ b^8 := pow_le_pow_right₀ hb (by decide : 5 ≤ (8:ℕ))
  have hb' : (√b)^16 = b^8 := by
    rw [show (16:ℕ) = 2*8 from rfl,pow_mul,Real.sq_sqrt (by linarith)]
  apply upper_sixteenth (by unfold ratio;positivity) (by positivity) (by positivity)
  calc
    _ ≤ (2*(G*H^3*b))/(P/b)^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2*G)*b^5*(H^3/P^4) := by field_simp
    _ ≤ (2*G)^16*b^8*(H^3/P^4) := by gcongr
    _ = _ := by rw [mul_pow (2*G),hb']

theorem volume_lift (hg : 1 ≤ G) (hl : 1 ≤ l) (hw : 1 ≤ w) (hb : 1 ≤ b)
    (hv : v ≤ G*l^2*w*b) : √v ≤ G*l*√w*√b := by
  have h := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by linarith)] at h
  exact h.trans (by gcongr; exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)

theorem diagonal_lift (hh : 0 < H) (hp : 0 < P) (hd : 1 ≤ d) (hb : d ≤ b) :
    √((P/b)/(H/d)) ≤ √(P/H) := by
  have hb' : 0 < b := by linarith
  apply Real.sqrt_le_sqrt
  rw [div_div_div_comm]
  exact div_le_self (by positivity) ((one_le_div (by positivity)).mpr hb)

theorem compare_rate (hh : 0 < H) (hp : 0 < P) (hg : 1 ≤ G)
    (hl : 1 ≤ l) (hw : 1 ≤ w) (hd : 1 ≤ d) (hb : d ≤ b)
    (hv : (V:ℝ) ≤ G*l^2*w*b) (hs : (q:ℝ) ≤ G*H^3*b) :
    rate H (H/d) (P/b) V q ≤
      2*G^2 * (P*H*errorSize H P) * l * √w / d := by
  have hb' := hd.trans hb
  have h₁ := diagonal_lift hh hp hd hb
  have h₂ := mul_le_mul (volume_lift hg hl hw hb' hv)
    (ratio_lift hh hp hg hb' (Nat.cast_nonneg _) hs)
    (by unfold ratio;positivity) (by positivity)
  have he : 1 ≤ 2*G^2*l*√w*b := by
    have hu : 1 ≤ √w := Real.one_le_sqrt.mpr hw
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hl) hu) hb'
  let A := 2*G^2*l*√w*b
  have h₃ : √((P/b)/(H/d)) ≤ A * √(P/H) :=
    h₁.trans (le_mul_of_one_le_left (by positivity) he)
  have h₄ : √(V:ℝ) * (ratio H (P/b) q)^(1/16:ℝ) ≤ A * (H^3/P^4)^(1/16:ℝ) := by
    apply h₂.trans_eq
    unfold A
    linear_combination G*l*√w * (2*G) * (H^3/P^4)^(1/16:ℝ) * Real.sq_sqrt (by linarith : 0 ≤ b)
  unfold rate
  refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity :
    0 ≤ P/b*(H/d))).trans_eq ?_
  rw [← mul_add,← errorSize]
  unfold A
  field_simp

end Blocks

end
end
end Cubics
