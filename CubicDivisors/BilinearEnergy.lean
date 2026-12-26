module

public import CubicDivisors.AlignedSquares
public import CubicDivisors.FourthMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The eighth power of a bilinear sum is controlled by the square of the energy -/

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

def bilinear (S : Finset ℕ) (u : ℕ → ZMod q) (α β : ℕ → ℂ) (a : ZMod q) :=
  ∑ x ∈ S, α x * wave S u β a (u x)

theorem bilinear_fourth (u : ℕ → ZMod q) (a : ZMod q)
    (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) (hβ : ∀ i ∈ S, ‖β i‖ ≤ 1) :
    ‖bilinear S u α β a‖^4 ≤ (S.card:ℝ)^4 *
      ∑ p ∈ S ×ˢ S, ‖wave S u (alignment S u β a) a (level u p)‖^2 := by
  have he := weighted_cs S (fun x ↦ wave S u β a (u x)) hα
  rw [aligned S u a β] at he
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [←pow_mul,mul_pow] at hh
  have hi := weighted_cs (S ×ˢ S) (fun p ↦ wave S u (alignment S u β a) a (level u p))
    (prod_bound hβ)
  refine hh.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
  rw [card_product,Nat.cast_mul,←mul_assoc]
  ring

theorem level_fourth (ha : IsUnit a) (u : ℕ → ZMod q) (hγ : ∀ x ∈ S, ‖γ x‖ ≤ 1) :
    (∑ p ∈ S ×ˢ S, ‖wave S u γ a (level u p)‖^2)^2 ≤
      q * energy S u ^ 2 := by
  rw [level_sum S u (fun l ↦ ‖wave S u γ a l‖^2)]
  simp only [nsmul_eq_mul]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun l ↦ ((pairs S u l).card:ℝ))
    (fun l ↦ ‖wave S u γ a l‖^2)
  rw [←energy_levels S u] at hc
  simp only [←pow_mul,show 2*2 = 4 from rfl] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left (fourth_moment ha u hγ)
    (energy_nonneg _ _)).trans_eq (by ring))

theorem bilinear_eighth (ha : IsUnit a) (u : ℕ → ZMod q)
    (hα : ∀ i ∈ S, ‖α i‖ ≤ 1) (hβ : ∀ i ∈ S, ‖β i‖ ≤ 1) :
    ‖bilinear S u α β a‖^8 ≤ (S.card:ℝ)^8 * q * energy S u ^ 2 := by
  have he := pow_le_pow_left₀ (by positivity) (bilinear_fourth u a hα hβ) 2
  rw [←pow_mul,mul_pow,←pow_mul] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (level_fourth (γ:=alignment S u β a) ha u (fun x _ ↦ align_bound _)) (by positivity))

def reciprocalSum (N : ℕ) (B j : ℤ) (a : ZMod q) (α β : ℕ → ℂ) :=
  ∑ x ∈ kept q N B j, ∑ y ∈ kept q N B j, α x * β y *
    ZMod.stdAddChar (a * (linear q B j x * linear q B j y)⁻¹)

theorem reciprocal_eq (N : ℕ) (B j : ℤ) (a : ZMod q) (α β : ℕ → ℂ) :
    reciprocalSum N B j a α β = bilinear (kept q N B j) (inverseAt q B j) α β a := by
  refine sum_congr rfl fun x hx ↦ ?_
  rw [wave,mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  have hi := ZMod.inv_mul_of_unit _ ((kept_mem.mp hx).2.mul (kept_mem.mp hy).2)
  have he : (linear q B j x * linear q B j y)⁻¹ =
      inverseAt q B j y * inverseAt q B j x := by
    apply ((kept_mem.mp hx).2.mul (kept_mem.mp hy).2).mul_right_cancel
    rw [hi]
    unfold inverseAt
    rw [show ∀ x y : ZMod q, y⁻¹*x⁻¹*(x*y) = y⁻¹*y*(x⁻¹*x)
      from fun x y ↦ by ring,ZMod.inv_mul_of_unit _ (kept_mem.mp hy).2,
      ZMod.inv_mul_of_unit _ (kept_mem.mp hx).2,one_mul]
  rw [he,phase,←mul_assoc a,mul_assoc]

end
end
end Cubics
