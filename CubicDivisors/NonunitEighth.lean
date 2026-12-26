module

public import CubicDivisors.MultiplierFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bilinear inequality with the original modulus and a nonunit frequency -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

open scoped ComplexConjugate
variable [NeZero q] {S : Finset ℕ} {u : ℕ → ZMod q} {α β γ : ℕ → ℂ}

theorem multiplied_eighth (ha : IsUnit a) (j : ℤ) (u : ℕ → ZMod q)
    (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) (hβ : ∀ i ∈ S, ‖β i‖ ≤ 1) :
    ‖bilinear S u α β (a*j)‖^8 ≤ (S.card:ℝ)^8 * common q j * q * energy S u ^ 2 := by
  let b := a*(j:ZMod q)
  let γ := alignment S u β b
  have he := pow_le_pow_left₀ (by positivity) (bilinear_fourth u b hα hβ) 2
  rw [←pow_mul,mul_pow,←pow_mul,level_sum S u (fun l ↦ ‖wave S u γ b l‖^2)] at he
  simp only [nsmul_eq_mul] at he
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun l ↦ ((pairs S u l).card:ℝ))
    (fun l ↦ ‖wave S u γ b l‖^2)
  rw [←energy_levels S u] at hc
  simp only [←pow_mul,show 2*2 = 4 from rfl] at hc
  have hf := fourth_multiplied (S:=S) (γ:=γ) ha j u (fun x _ ↦ align_bound _)
  have hh := hc.trans (mul_le_mul_of_nonneg_left hf (energy_nonneg _ _))
  exact he.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))

theorem nonunit_eighth (ha : IsUnit a) (l : ℤ)
    (hα : ∀ i ∈ kept q N B (l*j), ‖α i‖ ≤ 1)
    (hβ : ∀ i ∈ kept q N B (l*j), ‖β i‖ ≤ 1) :
    ‖reciprocalSum N B (l*j) (a*(j:ZMod q)) α β‖^8 ≤
      (N:ℝ)^8 * common q j * q * progressionEnergy q N B (l*j) ^ 2 := by
  rw [reciprocal_eq]
  refine (multiplied_eighth ha j _ hα hβ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast kept_count ..) _

end
end
end Cubics
