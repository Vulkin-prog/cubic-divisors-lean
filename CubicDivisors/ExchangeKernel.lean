module

public import CubicDivisors.NonunitEighth
public import CubicDivisors.ExchangeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchange without reducing the modulus or requiring a short progression -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

variable {H P H₁ Q n g K ε X R L Y δ : ℝ} {M V J i k m : ℕ} {l : ℤ}

variable {S T : Finset ℕ} {f g : ℕ → ℕ} {F G : ℕ → ℕ → ℂ}
variable {α β : ℕ → ℂ}

def Rect (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ α β : ℕ → ℂ, (∀ i ∈ S, ‖α i‖ ≤ 1) → (∀ i ∈ S, ‖β i‖ ≤ 1) →
    ‖∑ x ∈ S, ∑ y ∈ S, α x * β y * F x y‖ ≤ K

def kernel [NeZero q] (B l j : ℤ) (a : ZMod q) (x y : ℕ) :=
  ZMod.stdAddChar (a*(j:ZMod q) * (linear q B (l*j) x * linear q B (l*j) y)⁻¹)

theorem exchange_kernel (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H P : ℝ) (q N : ℕ) [NeZero q] (B l j : ℤ) (a : ZMod q),
      0 < P → P ≤ H → P ≤ q → P ≤ N → IsUnit a → IsUnit (l:ZMod q) →
      Rect (kept q N B (l*j)) (kernel B l j a)
        (K*q^ε * common q j * (N:ℝ)^2 * ratio H P q ^ (1/8:ℝ)) := by
  obtain ⟨K,hK,h⟩ := energy_all hε
  refine ⟨2*K,by linarith,?_⟩
  intro H P q N _ B l j a hp hH hq hn ha hl α β hα hβ
  have hn' := hp.trans_le hn
  have hN : 0 < N := by exact_mod_cast hn'
  have hq' := NeZero.pos q
  have hQ : 1 ≤ (q:ℝ) := by exact_mod_cast hq'
  have hK' := one_le_mul_of_one_le_of_one_le hK (one_le_rpow hQ hε.le)
  have he := h q N B (l*j) hq' hN
  rw [common_unit hl,seven_halves hN] at he
  obtain ⟨hu,hv,hw⟩ := ratio_bounds hp hH hq hn
  have hr := ratio_nonneg (hp.trans_le hH).le (Nat.cast_nonneg q) P
  have hg := common_one hq' j
  have he' := (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans
    (exchange_normalize hn' (hp.trans_le hq) hK' hg hu hv hw)
  have hh := (nonunit_eighth ha l hα hβ).trans
    (scale_eighth (energy_nonneg _ _) hn' (hp.trans_le hq) hK' hg hr he')
  have hk : 0 < K := by linarith
  rw [←mul_assoc 2 K] at hh
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show (8:ℕ) ≠ 0 by decide)).mp hh

end
end
end Cubics
