module

public import CubicDivisors.DivisorWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The divisor-weighted consequence following Theorem 1.2 -/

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

theorem three_costs (hH : 0 < H) (B C T ε : ℝ) :
    B*H^(ε/3) * (B*H^(ε/3)) * (C*H^(ε/3)*T) =
      B*B*C * H^ε * T := by
  calc
    _ = B*B*C * (H^(ε/3) * H^(ε/3) * H^(ε/3)) * T := by ring
    _ = _ := by
      rw [← Real.rpow_add hH, ← Real.rpow_add hH,show ε/3+ε/3+ε/3 = ε by ring]

theorem weighted_maximal (hf : Cubic F) (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      ∀ W : Span → Span → Prop, Within X W →
      ∀ α β, divisorWeight F (H^3) A α → divisorWeight F P A β →
        doubleMax F (H^3) P α β W ≤ B*H^ε * cost (H^3*P) (errorSize H P) X ∧
        doubleMax F P (H^3) β α W ≤ B*H^ε * cost (H^3*P) (errorSize H P) X := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨B,hB,hb⟩ := divisor_scale ha he'
  obtain ⟨C,hC,hc⟩ := maximal_strong hf he'
  refine ⟨B*B*C,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB hB) hC,?_⟩
  intro H P X hH hp hu hx W hw α β hα hβ
  have hh : 0 < H := by linarith
  have hD : 0 < B*H^(ε/3) := by positivity
  have u := weight_cap (hb H hH) le_rfl hα
  have v := weight_cap (hb H hH) (hu.trans (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))) hβ
  obtain ⟨hl,hr⟩ := hc H P X hH hp hu hx W hw
  rw [← three_costs hh]
  exact ⟨reduce_weights hD u v hw hl,reduce_weights hD v u hw hr⟩

end Interval

end
end
end Cubics
