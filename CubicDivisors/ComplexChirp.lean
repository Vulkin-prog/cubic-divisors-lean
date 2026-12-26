module

public import CubicDivisors.SeparationCost
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Gaussian factorization for the bilinear real phase -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open Complex (I)

def wave (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)

def shape (R : ℝ) : ℂ := 1 + R * I

def factor (R : ℝ) : ℂ := ((Real.pi:ℂ)/shape R) ^ (1/2 : ℂ)

def left (R u x : ℝ) : ℂ :=
  (factor R)⁻¹ * Complex.exp (((Real.pi*x:ℝ):ℂ)^2 / shape R) * wave (x*u)

def right (R u y : ℝ) : ℂ :=
  Complex.exp (-shape R * ((u:ℂ) - y)^2)

@[simp] theorem shape_re (R : ℝ) : (shape R).re = 1 := by simp [shape]

theorem shape_ne (R : ℝ) : shape R ≠ 0 := by
  intro h
  have := shape_re R
  simp [h] at this

theorem factor_ne (R : ℝ) : factor R ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (shape_ne R)

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem expand_right (R x y u : ℝ) :
    wave (x*u) * right R u y =
      Complex.exp (-shape R * u^2 +
        (2 * shape R * y + 2 * Real.pi * x * I) * u + -shape R * y^2) := by
  unfold wave right
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem integrable_left_right (R x y : ℝ) :
    Integrable fun u ↦ left R u x * right R u y := by
  simp only [left, mul_assoc]
  simp only [expand_right]
  exact ((integrable_cexp_quadratic (b := shape R) (by simp)
    (2 * shape R * y + 2 * Real.pi * x * I) (-shape R * y ^ 2)).const_mul _).const_mul _

theorem gaussian_wave (R x y : ℝ) :
    (∫ u : ℝ, wave (x*u) * right R u y) =
      factor R * (wave (x*y) * Complex.exp (-(((Real.pi*x:ℝ):ℂ)^2 / shape R))) := by
  simp only [expand_right]
  rw [integral_cexp_quadratic (b := -shape R) (by simp),neg_neg]
  unfold factor wave
  rw [← Complex.exp_add]
  congr 2
  push_cast
  have h := shape_ne R
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem factorization (R x y : ℝ) :
    (∫ u : ℝ, left R u x * right R u y) = wave (x*y) := by
  simp only [left, mul_assoc, integral_const_mul, gaussian_wave, Complex.exp_neg]
  have h := factor_ne R
  have he := Complex.exp_ne_zero (((Real.pi*x:ℝ):ℂ)^2 / shape R)
  field_simp

end Separation

end
end
end Cubics
