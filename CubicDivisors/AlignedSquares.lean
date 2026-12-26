module

public import CubicDivisors.WeightedFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transposing a sum of squares without any nonvanishing assumption -/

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

def align (z : ℂ) := conj z / z

theorem align_bound (z : ℂ) : ‖align z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [align,hz]
  rw [align,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hz)]

theorem align_square (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = align z * z^2 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [align,Complex.ofReal_pow,←Complex.conj_mul',sq,←mul_assoc,div_mul_cancel₀ _ hz]

theorem weighted_cs {ι : Type*} (T : Finset ι) (f : ι → ℂ) {b : ι → ℂ}
    (hb : ∀ i ∈ T, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ T, b i * f i‖^2 ≤ T.card * ∑ i ∈ T, ‖f i‖^2 := by
  have hh : ‖∑ i ∈ T, b i * f i‖ ≤ ∑ i ∈ T, ‖f i‖ := by
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb i hi)
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1:ℝ)) (fun i ↦ ‖f i‖)

theorem transpose_square (S : Finset ℕ) (u : ℕ → ZMod q) (a : ZMod q)
    (β γ : ℕ → ℂ) :
    ∑ x ∈ S, γ x * wave S u β a (u x)^2 =
      ∑ p ∈ S ×ˢ S, prodWeight β p * wave S u γ a (level u p) := by
  simp_rw [wave_square]
  unfold wave
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [phase_symm]
  ring

def alignment (S : Finset ℕ) (u : ℕ → ZMod q) (β : ℕ → ℂ)
    (a : ZMod q) (x : ℕ) := align (wave S u β a (u x))

theorem aligned (S : Finset ℕ) (u : ℕ → ZMod q) (a : ZMod q) (β : ℕ → ℂ) :
    (∑ x ∈ S, ‖wave S u β a (u x)‖^2) =
      ‖∑ p ∈ S ×ˢ S, prodWeight β p *
        wave S u (alignment S u β a) a (level u p)‖ := by
  have hn : 0 ≤ ∑ x ∈ S, ‖wave S u β a (u x)‖^2 := by positivity
  rw [←transpose_square,←Real.norm_of_nonneg hn,←Complex.norm_real,Complex.ofReal_sum]
  exact congrArg norm (sum_congr rfl fun i _ ↦ align_square _)

end
end
end Cubics
