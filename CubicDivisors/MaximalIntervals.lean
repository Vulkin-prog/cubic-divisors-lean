module

public import CubicDivisors.LogarithmicPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.2 with both orientations and the full interval supremum -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

open Blocks

theorem cost_nonneg (hk : 0 ≤ K) (hb : 0 ≤ B) (hx : 0 ≤ X) :
    0 ≤ cost K B X := by unfold cost;positivity

theorem RootTests.final (ht : RootTests F M P H B (C*H^(ε/3)*(M*P)))
    (hC : 1 ≤ C) (hε : 0 < ε) (hx : 0 ≤ X)
    (hβ : rootWeight F P β) {W : Span → Span → Prop} (hw : Within X W) :
    maximal F M P β W ≤
      (240*C*(logFee*(1+1/(ε/3))^2))*H^ε * cost (M*P) B X := by
  have hm := ht.left
  have hp := ht.right
  have hk : 0 < M*P := by positivity
  have hc := cost_nonneg hk.le ht.rate hx
  refine (ht.maximal_bound hx hβ hw).trans ?_
  calc
    _ = 240*C*(fee H*H^(ε/3)*(1+log H))*cost (M*P) B X := by
      rw [← cost_eq hk];ring
    _ ≤ 240*C*(logFee*(1+1/(ε/3))^2*H^ε)*cost (M*P) B X := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fee_price ht.high hε)
        (by positivity)) hc
    _ = _ := by ring

/-- All pairs of intervals in each family may be selected independently by
the root on the first modulus of the orientation being tested. We require
only absolute endpoint bounds on the interval of integers. -/
theorem maximal_strong (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      ∀ W : Span → Span → Prop, Within X W →
      (∀ β, rootWeight F P β →
        maximal F (H^3) P β W ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) ∧
      (∀ α, rootWeight F (H^3) α →
        maximal F P (H^3) α W ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) := by
  obtain ⟨C,hC,ht⟩ := tests_exist hf (show 0 < ε/3 by positivity)
  have he : 1 ≤ 1+1/(ε/3) := le_add_of_nonneg_right (by positivity)
  refine ⟨240*C*(logFee*(1+1/(ε/3))^2),one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_mul_of_one_le_of_one_le logFee_one (one_le_pow₀ he)),?_⟩
  intro H P X hh hp hu hx W hw
  have h₀ := ht H P hh hp hu
  refine ⟨fun _ hβ => h₀.final hC hε hx hβ hw,?_⟩
  intro α hα
  have h₁ := h₀.swap
  rw [mul_comm (H^3) P] at h₁ ⊢
  exact h₁.final hC hε hx hα hw

/-- The two inequalities of Theorem 1.2, with `M = H^3`. The bounds also
apply below the stated ranges for P and X. -/
theorem theorem_1_2 (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P X : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H → 0 ≤ X →
      (∀ β, rootWeight F P β →
        maximal F (H^3) P β (Allowed X P) ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) ∧
      (∀ α, rootWeight F (H^3) α →
        maximal F P (H^3) α (Allowed X (H^3)) ≤ C*H^ε * cost (H^3*P) (errorSize H P) X) := by
  obtain ⟨C,hC,ht⟩ := maximal_strong hf hε
  refine ⟨C,hC,fun H P X hh hp hu hx => ?_⟩
  exact ⟨(ht H P X hh hp hu hx _ (standard hx (by positivity : 0 ≤ P))).1,
    (ht H P X hh hp hu hx _ (standard hx (by positivity : 0 ≤ H^3))).2⟩

end Interval

end
end
end Cubics
