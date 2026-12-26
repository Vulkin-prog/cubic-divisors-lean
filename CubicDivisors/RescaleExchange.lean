module

public import CubicDivisors.GridIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchange with bounded multiplicities instead of normalized weights -/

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

def rate (H H₁ P : ℝ) (V q : ℕ) :=
  P*H₁*(√(P/H₁) + √(V:ℝ)*(ratio H P q)^(1/16:ℝ))

theorem rate_nonneg (hH : 0 ≤ H) (h₁ : 0 ≤ H₁) (hp : 0 ≤ P) (V q : ℕ) :
    0 ≤ rate H H₁ P V q := by
  unfold rate ratio
  positivity

def Estimate (H K : ℝ) : Prop :=
  ∀ (H₁ P X Y : ℝ) (V q : ℕ) [NeZero q] (B l : ℤ) (a : ZMod q)
    (w : ZMod V → ℤ → ℂ) (b : ℕ → ℤ → ℂ),
    1 ≤ H₁ → H₁ ≤ H → 1 ≤ P → P ≤ H → P ≤ q → (q:ℝ) ≤ H^4 →
    Y-X ≤ 4*H₁ → 0 < V → IsUnit a → IsUnit (l:ZMod q) →
    Exchange.supported q B l w X Y → (∀ c x, ‖w c x‖ ≤ 1) →
    Exchange.periodic P b → (∀ p ∈ dyad P, ∀ x, ‖b p x‖ ≤ 1) →
    ‖Exchange.exchangeSum P B l a w b‖ ≤ K*rate H H₁ P V q

theorem estimate (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℝ, Estimate H (K*H^ε) := by
  obtain ⟨K,hK,h⟩ := Exchange.exchange_strong (by norm_num : (1:ℝ) ≤ 4) hε
  refine ⟨K,hK,?_⟩
  intro H H₁ P X Y V q _ B l a w b h₁ hh hp₁ hp hq hQ hI hV ha hl hs hw hb hn
  exact (h _ _ _ _ _ _ _ _ _ _ _ _ h₁ hh hp₁ hp hq hQ hI hV ha hl hs hw hb hn).trans_eq
    (by unfold rate;ring)

theorem Estimate.apply (he : Estimate H K) {X Y : ℝ} [NeZero q] {B l : ℤ} {a : ZMod q}
    {w : ZMod V → ℤ → ℂ} {b : ℕ → ℤ → ℂ} (hE : 0 < E)
    (h₁ : 1 ≤ H₁) (hh : H₁ ≤ H) (hp₁ : 1 ≤ P) (hp : P ≤ H) (hq : P ≤ q)
    (hQ : (q:ℝ) ≤ H^4) (hI : Y-X ≤ 4*H₁) (hV : 0 < V)
    (ha : IsUnit a) (hl : IsUnit (l:ZMod q))
    (hs : Exchange.supported q B l w X Y) (hw : ∀ c x, ‖w c x‖ ≤ E)
    (hb : Exchange.periodic P b) (hn : ∀ p ∈ dyad P, ∀ x, ‖b p x‖ ≤ E) :
    ‖Exchange.exchangeSum P B l a w b‖ ≤ E^2*(K*rate H H₁ P V q) := by
  let w' (c x) := w c x / (E:ℂ)
  let b' (p x) := b p x / (E:ℂ)
  have hc : (E:ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hu {u : ℂ} (h : ‖u‖ ≤ E) : ‖u / (E:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE]
    exact div_le_one_of_le₀ h hE.le
  have he' := he H₁ P X Y V q B l a w' b' h₁ hh hp₁ hp hq hQ hI hV ha hl
    (fun c x h => hs c x (fun e => h (by simp [w',e])))
    (fun c x => hu (hw c x))
    (fun p h x => by simp only [b',hb p h x])
    (fun p h x => hu (hn p h x))
  have hi : Exchange.exchangeSum P B l a w b =
      (E:ℂ)^2 * Exchange.exchangeSum P B l a w' b' := by
    unfold Exchange.exchangeSum
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_finsum]
    refine finsum_congr fun x => ?_
    unfold Exchange.summand w' b'
    field_simp
  rw [hi,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left he' (sq_nonneg _)

end Blocks

end
end
end Cubics
