module

public import CubicDivisors.MaximalIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed real powers of the divisor function on both root weights -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

open Cubics.Expansion Cubics.Summation Cubics.Blocks
open scoped Polynomial
variable {F : ℤ[X]} {A C D H X P M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {W : Span → Span → Prop}

def divisorWeight (F : ℤ[X]) (M A : ℝ) (α : ℕ → ℕ → ℂ) :=
  ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ (m.divisors.card:ℝ)^A

def doubleMax (F : ℤ[X]) (M P : ℝ) (α β : ℕ → ℕ → ℂ) (W : Span → Span → Prop) :=
  ∑ m ∈ dyad M, ∑ x ∈ res F m, ‖α m x‖ *
    ⨆ p : Options W, ‖delta F P β m x p.val.1 p.val.2‖

theorem divisor_scale (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H : ℝ, 2 ≤ H → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 2*H^3 →
      (m.divisors.card:ℝ)^A ≤ B * H^ε := by
  let δ := ε / (3*(A+1))
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨B,hB,hb⟩ := PrimeVariance.divisor_bound hd
  refine ⟨(B*2^δ)^A,one_le_rpow
    (one_le_mul_of_one_le_of_one_le hB (one_le_rpow (by norm_num) hd.le)) ha,?_⟩
  intro H hh m hm hu
  have hh' : 0 < H := by linarith
  calc
    _ ≤ (B*((2:ℝ)*H^3)^δ)^A := by
      apply rpow_le_rpow (by positivity) _ ha
      exact (hb m hm.ne').trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) hu hd.le) (by linarith))
    _ = (B*2^δ)^A * H^(3*δ*A) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ H^3),
        ← mul_assoc, mul_rpow (by positivity) (by positivity : 0 ≤ (H^3)^δ),
        ← rpow_natCast_mul hh'.le,← rpow_mul hh'.le];push_cast;rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le (by linarith)
      have hd' : δ * (3*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

theorem weight_cap (h : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 2*H^3 → (m.divisors.card:ℝ)^A ≤ D)
    (hu : M ≤ H^3) (ha : divisorWeight F M A α) :
    ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ D := by
  intro m hm x hx
  have hp := Exchange.dyad_pos hm
  have hl := (Nat.le_floor_iff' hp.ne').mp (mem_Ioc.mp hm).2
  exact (ha _ hm _ hx).trans (h _ hp (by linarith))

def normalized (D : ℝ) (β : ℕ → ℕ → ℂ) (m x : ℕ) := β m x / D

theorem delta_scale (hD : 0 < D) (F : ℤ[X]) (P : ℝ) (β : ℕ → ℕ → ℂ) (m x : ℕ) (I J : Span) :
    ‖delta F P β m x I J‖ = D * ‖delta F P (normalized D β) m x I J‖ := by
  have he : delta F P β m x I J = D * delta F P (normalized D β) m x I J := by
    unfold delta
    simp only [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun z _ => ?_
    rw [← mul_assoc,normalized,mul_div_cancel₀ _ (by exact_mod_cast hD.ne')]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]

theorem reduce_weights (hD : 0 < D)
    (hα : ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ D)
    (hβ : ∀ m ∈ dyad P, ∀ x ∈ res F m, ‖β m x‖ ≤ D)
    (hw : Within X W)
    (hu : ∀ b, rootWeight F P b → maximal F M P b W ≤ C) :
    doubleMax F M P α β W ≤ D*D*C := by
  have hb : rootWeight F P (normalized D β) := by
    intro m hm x hx
    rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
    exact div_le_one_of_le₀ (hβ m hm x hx) hD.le
  obtain ⟨I,J,hij⟩ := hw.1
  let _ : Nonempty (Options W) := ⟨⟨(I,J),hij⟩⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu _ hb) (by positivity))
  rw [doubleMax,maximal]
  simp only [mul_sum]
  refine sum_le_sum fun m hm => sum_le_sum fun x hx => ?_
  simp only [delta_scale hD F P β,← Real.mul_iSup_of_nonneg hD.le,← mul_assoc]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hα m hm x hx) hD.le)
  exact Real.iSup_nonneg fun _ => norm_nonneg _

end Interval

end
end
end Cubics
