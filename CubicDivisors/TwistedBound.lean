module

public import CubicDivisors.CompletedSum
public import CubicDivisors.ExchangeNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic exchange inequality, uniform for every shorter interval -/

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

theorem constant_exists (d e : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ d ≤ K^2 ∧ e ≤ K^2 := by
  let K := max 1 (max d e)
  have he : 1 ≤ K := le_max_left ..
  have h : K ≤ K^2 := by nlinarith
  exact ⟨K,he,le_trans (le_trans (le_max_left ..) (le_max_right ..)) h,
    le_trans (le_trans (le_max_right ..) (le_max_right ..)) h⟩

theorem twisted_bound (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H H₁ P : ℝ) (M V q : ℕ) [NeZero q]
      (B l : ℤ) (a : ZMod q) (W b : ℕ → ℕ → ℂ),
      1 ≤ H₁ → H₁ ≤ H → 1 ≤ P → P ≤ H → P ≤ q → (q:ℝ) ≤ H^4 →
      (M:ℝ) ≤ C*H₁ → 0 < V → IsUnit a → IsUnit (l:ZMod q) →
      goodWeights q M B l V W → bounded P q b →
      ‖twisted P V M B l a W b‖ ≤ K*H^ε*P*H₁*
        (√(P/H₁)+√(V:ℝ)*ratio H P q^(1/16:ℝ)) := by
  have hδ : 0 < ε/5 := by positivity
  obtain ⟨A,hA,hk⟩ := kernel_bound hδ
  obtain ⟨T,hT,ht⟩ := costs hc hδ
  obtain ⟨K,hK,h₁,h₂⟩ := constant_exists (8*C) (64*C^2*(A*T))
  refine ⟨K,hK,?_⟩
  intro H H₁ P M V q _ B l a W b hH₁ hh hp hP hq hQ hM hV ha hl hw hb
  have hH := hH₁.trans hh
  have hH' : 0 < H := by linarith
  have hc' : 0 < C := by linarith
  have hp' : 0 < P := by linarith
  have hA' : 0 < A := by linarith
  have ht' := ht H P M q hH hp
    (hM.trans (mul_le_mul_of_nonneg_left hh hc'.le)) (NeZero.pos _)
  have he := combined_loss hA'.le hT.le hH hε hQ ht'
  have hr := ratio_nonneg hH'.le (Nat.cast_nonneg q) P
  have hs := hk H P q l (-a*(l:ZMod q)) hp' hP hq (ha.neg.mul hl) hl
  have hf := finite hp hV (by positivity) hs hw hb
  refine normalize_square hc' hp' (by linarith) (Nat.cast_nonneg _) hM
    (Nat.cast_nonneg _) hr (by positivity) he (one_le_rpow hH hε.le) hK h₁ h₂ ?_
  exact hf.trans_eq (by ring)


end Exchange

end
end
end Cubics
