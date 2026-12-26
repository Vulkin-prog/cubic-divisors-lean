module

public import CubicDivisors.RatioLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for all groups outside the range of the periodic estimate -/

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

theorem barrier_left (hh : 1 ≤ H) (hp : 1 ≤ P) : 1 ≤ √H*errorSize H P := by
  refine le_trans (b := √H*√(P/H)) ?_ ?_
  · rw [← Real.sqrt_mul (by positivity),mul_div_cancel₀ _ (by positivity)]
    exact Real.one_le_sqrt.mpr hp
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity :
      0 ≤ (H^3/P^4)^(1/16:ℝ))) (by positivity)

theorem barrier_right (hh : 1 ≤ H) (hp : 1 ≤ P) : 1 ≤ P*errorSize H P := by
  have he : 1 ≤ P^16*(H^3/P^4) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ hp (by decide : 4 ≤ (16:ℕ))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))
  have hl := upper_sixteenth zero_le_one (by linarith : 0 ≤ P) (by positivity) he
  rw [Real.one_rpow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity :
    0 ≤ √(P/H))) (by positivity))

theorem price_pos (hh : 1 ≤ H) (hg : 1 ≤ G) (hl : 1 ≤ l) (hw : 1 ≤ w)
    (hu : 0 < u) (hv : u ≤ G*H^3) :
    1 ≤ G*(l*√(w*(H^3/u))) := by
  have hr : 1 ≤ G^2*(H^3/u) := by
    rw [← mul_div_assoc,one_le_div hu]
    exact hv.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have he := Real.one_le_sqrt.mpr hr
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith)] at he
  apply he.trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) hw)).trans
    (le_mul_of_one_le_left (by positivity) hl)

theorem large_column (hh : 1 ≤ H) (hp : 1 ≤ P)
    (hb : P ≤ G*b) (ha : 1 ≤ G*a) :
    1 ≤ 2*G^2*b*a*errorSize H P := by
  have he := one_le_mul_of_one_le_of_one_le (hp.trans hb) ha
  have hy : P ≤ 2*G^2*b*a := by
    nlinarith only [hp,hb,he,mul_le_mul_of_nonneg_left ha (show 0 ≤ G*b by linarith)]
  exact (barrier_right hh hp).trans
    (mul_le_mul_of_nonneg_right hy (error_nonneg (by linarith) P))

theorem small_core (hh : 1 ≤ H) (hp : 1 ≤ P) (hg : 1 ≤ G) (hb : 1 ≤ b)
    (ha : 0 ≤ a) (hl : l ≤ 2*H) (hq : 0 < q₁) (hs : q₁ ≤ H)
    (he : a^2*l*q₁ = H^3) :
    1 ≤ 2*G^2*b*a*errorSize H P := by
  have hy : H^3 ≤ a^2*(2*H)*H := he.ge.trans (by gcongr)
  have hz : √H ≤ 2*a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,le_of_mul_le_mul_right ?_ (by positivity : 0 < H^2)⟩
    nlinarith only [hy,mul_nonneg (sq_nonneg a) (sq_nonneg H)]
  have he' : √H ≤ 2*G^2*b*a := by
    calc
      _ ≤ 2*1^2*1*a := by norm_num;exact hz
      _ ≤ _ := by gcongr
  exact (barrier_left hh hp).trans
    (mul_le_mul_of_nonneg_right he' (error_nonneg (by linarith) P))

end Blocks

end
end
end Cubics
