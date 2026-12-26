module

public import CubicDivisors.IntegerInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 4.1 on an arbitrary real interval with all weights present -/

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

/-- The extra lower powers on P and q are unnecessary for this estimate. -/
theorem exchange_strong (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H H₁ P X Y : ℝ) (V q : ℕ) [NeZero q]
      (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ),
      1 ≤ H₁ → H₁ ≤ H → 1 ≤ P → P ≤ H → P ≤ q → (q:ℝ) ≤ H^4 →
      Y-X ≤ C*H₁ → 0 < V → IsUnit a → IsUnit (l:ZMod q) →
      supported q B l w X Y → (∀ c x, ‖w c x‖ ≤ 1) →
      periodic P β → (∀ p ∈ dyad P, ∀ x, ‖β p x‖ ≤ 1) →
      ‖exchangeSum P B l a w β‖ ≤ K*H^ε*P*H₁*
        (√(P/H₁)+√(V:ℝ)*ratio H P q^(1/16:ℝ)) := by
  obtain ⟨K,hK,h⟩ := twisted_bound (show 1 ≤ C+2 by linarith) hε
  refine ⟨K,hK,?_⟩
  intro H H₁ P X Y V q _ B l a w β hH₁ hh hp hP hq hQ hI hV ha hl hs hw hper hb
  obtain ⟨d,M,hM,hi⟩ := interval_width hH₁ hc hI
  rw [translation a hs hi hper]
  apply h _ _ _ _ _ _ _ _ _ _ _ hH₁ hh hp hP hq hQ hM hV ha hl
  · intro c _ x _
    exact hw _ _
  intro p h₀ x _
  exact hb _ (moduli_mem.mp h₀).1 _

/-- Lemma 4.1. The implicit length constant C and ε are the only dependencies. -/
theorem lemma_4_1 (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H H₁ P X Y : ℝ) (V q : ℕ) [NeZero q]
      (B l A : ℤ) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ),
      2 ≤ H → 1 ≤ H₁ → H₁ ≤ H → H^(2/3:ℝ) ≤ P → P ≤ H →
      H^(5/2:ℝ) ≤ q → (q:ℝ) ≤ H^4 → Y-X ≤ C*H₁ → 0 < V →
      (A*l).natAbs.Coprime q →
      supported q B l w X Y → (∀ c x, ‖w c x‖ ≤ 1) →
      periodic P β → (∀ p ∈ dyad P, ∀ x, ‖β p x‖ ≤ 1) →
      ‖exchangeSum P B l (A:ZMod q) w β‖ ≤ K*H^ε*P*H₁*
        (√(P/H₁)+√(V:ℝ)*(((H^3+q)/P^4)^(1/16:ℝ))) := by
  obtain ⟨K,hK,h⟩ := exchange_strong hc hε
  refine ⟨K,hK,?_⟩
  intro H H₁ P X Y V q _ B l A w β hH hH₁ hh hp hP hq hQ hI hV ha hs hw hper hb
  have hH' : 1 ≤ H := by linarith
  have hp' := (one_le_rpow hH' (by norm_num : (0:ℝ) ≤ 2/3)).trans hp
  have hu : H ≤ H^(5/2:ℝ) := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le hH'
      (by norm_num : (1:ℝ) ≤ 5/2)
  have he := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have ht : IsUnit (((A*l:ℤ)):ZMod q) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs] at he
    rcases abs_choice (A*l) with h'|h'
    · rwa [h'] at he
    rw [h',Int.cast_neg] at he
    simpa only [neg_neg] using he.neg
  rw [Int.cast_mul,IsUnit.mul_iff] at ht
  exact h _ _ _ _ _ _ _ _ _ _ _ _ hH₁ hh hp' hP (hP.trans (hu.trans hq)) hQ hI hV
    ht.1 ht.2 hs hw hper hb

end Exchange

end
end
end Cubics
