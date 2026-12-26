module

public import CubicDivisors.IndexSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A summable majorant for the width of the index sublevel set -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {x y z a h c A η : ℝ} {r s r' : ℂ}

def width (T x : ℝ) := T^3 / (T+x)^2

theorem width_nonneg (ht : 0 ≤ T) (x : ℝ) : 0 ≤ width T x :=
  div_nonneg (by positivity) (sq_nonneg _)

theorem width_price (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < T) (hc : 0 < η) (h : η ≤ 1) (ha : 0 ≤ a)
    (hxy : x ≤ y) (hxz : x ≤ z) (hp : x*y*z ≤ T^3)
    (hy' : η*a ≤ 2*y) (hz' : η*a ≤ 2*z) :
    x ≤ (10/η^2)*width T a := by
  have hh : x ≤ T := by
    apply (pow_le_pow_iff_left₀ hx ht.le (by decide : (3:ℕ) ≠ 0)).mp
    rw [pow_succ,sq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxy hx) hxz hx (by positivity)).trans hp
  have ht' : x*(η*T)^2 ≤ T^3 := by
    rw [show T^3 = T*T^2 by ring]
    exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) (by nlinarith : η*T ≤ T) 2)
      (sq_nonneg _) ht.le
  have ha' : x*(η*a)^2 ≤ 4*T^3 := by
    have hh' := mul_le_mul_of_nonneg_left
      (mul_le_mul hy' hz' (by positivity) (by positivity)) hx
    nlinarith only [hh',hp]
  rw [width,div_mul_div_comm,le_div_iff₀ (by positivity)]
  have he := mul_nonneg hx (sq_nonneg (η*T-η*a))
  nlinarith only [he,ht',ha']

def gap (r : ℂ) (u v : ℤ) := ‖(u:ℂ)-r*v‖

theorem far_gap {u v : ℤ} (he : η ≤ ‖r-s‖) (h : gap r u v ≤ gap s u v) :
    η * |(v:ℝ)| ≤ 2*gap s u v := by
  calc
    _ ≤ ‖r-s‖ * ‖(v:ℂ)‖ := by rw [Complex.norm_intCast];gcongr
    _ = ‖((u:ℂ)-s*v)-((u:ℂ)-r*v)‖ := by rw [← norm_mul];congr 1;ring
    _ ≤ gap s u v + gap r u v := norm_sub_le ..
    _ ≤ _ := by linarith

theorem nearest {u v : ℤ} (ht : 0 < T) (hc : 0 < η) (h : η ≤ 1)
    (hs : η ≤ ‖r-s‖) (hr : η ≤ ‖r-r'‖)
    (hp : gap r u v * gap s u v * gap r' u v ≤ T^3)
    (h₁ : gap r u v ≤ gap s u v) (h₂ : gap r u v ≤ gap r' u v) :
    |(u:ℝ)-r.re*v| ≤ (10/η^2)*width T |(v:ℝ)| := by
  have hw := width_price (show 0 ≤ gap r u v from norm_nonneg _)
    (show 0 ≤ gap s u v from norm_nonneg _)
    ht hc h (abs_nonneg _) h₁ h₂ hp (far_gap hs h₁) (far_gap hr h₂)
  apply le_trans _ hw
  simpa [gap] using Complex.abs_re_le_norm ((u:ℂ)-r*v)

theorem width_cover {B C₁ D : ℤ} (h : Anisotropic B C₁ D) :
    ∃ (K : ℝ) (S : Finset ℝ), 1 ≤ K ∧ S.card ≤ 3 ∧ ∀ (T : ℝ) (u v : ℤ), 0 < T →
      |((idx B C₁ D u v:ℤ):ℝ)| ≤ T^3 →
      ∃ r ∈ S, |(u:ℝ)-r*v| ≤ K*width T |(v:ℝ)| := by
  obtain ⟨r,s,t,hf⟩ := slopes h
  let η := min 1 (min ‖r-s‖ (min ‖r-t‖ ‖s-t‖))
  have hp : 0 < η := lt_min (by norm_num) (lt_min
    (norm_pos_iff.mpr (sub_ne_zero.mpr hf.rs))
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hf.rt))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hf.st))))
  obtain ⟨h₁,he⟩ := le_min_iff.mp (le_refl η)
  obtain ⟨hrs,he⟩ := le_min_iff.mp he
  obtain ⟨hrt,hst⟩ := le_min_iff.mp he
  refine ⟨10/η^2,{r.re,s.re,t.re},(one_le_div (by positivity)).mpr (by nlinarith),?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (by simp)))
  intro T u v ht hi
  have hh : gap r u v * gap s u v * gap t u v ≤ T^3 := by
    unfold gap
    rwa [← norm_mul,← norm_mul,← hf.form,Complex.norm_intCast]
  rcases le_total (gap r u v) (gap s u v) with h|h
  · rcases le_total (gap r u v) (gap t u v) with hx|hx
    · exact ⟨r.re,by simp,nearest ht hp h₁ hrs hrt hh h hx⟩
    · exact ⟨t.re,by simp,nearest ht hp h₁ (by rwa [norm_sub_rev])
        (by rwa [norm_sub_rev]) (by rw [mul_assoc, mul_comm];exact hh) hx (hx.trans h)⟩
  · rcases le_total (gap s u v) (gap t u v) with hx|hx
    · exact ⟨s.re,by simp,nearest ht hp h₁ (by rwa [norm_sub_rev]) hst
        (by rw [mul_comm (gap s u v)];exact hh) h hx⟩
    · exact ⟨t.re,by simp,nearest ht hp h₁ (by rwa [norm_sub_rev])
        (by rwa [norm_sub_rev]) (by rw [mul_assoc,mul_comm];exact hh) (hx.trans h) hx⟩

end Summation

end
end
end Cubics
