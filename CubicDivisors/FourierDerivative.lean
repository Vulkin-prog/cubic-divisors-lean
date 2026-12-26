module

public import CubicDivisors.FourierPhase
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration by parts as multiplication by two separate factors -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open FourierTransform
variable {X Y : Type*} {f : ℝ → ℂ} {B R σ x : ℝ}

open Complex (I)
open scoped ContDiff

def band (p : X → ℝ) : Prop := ∀ j, 1/2 ≤ |p j| ∧ |p j| ≤ 1

theorem band.ne {p : X → ℝ} (h : band p) (x : X) : p x ≠ 0 := by
  apply abs_pos.mp
  exact lt_of_lt_of_le (by norm_num) (h x).1

theorem band.inv {p : X → ℝ} (h : band p) (x : X) : ‖(p x : ℂ)⁻¹‖ ≤ 2 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa only [one_div] using (h x).1)

def inverseFreq (σ : ℝ) : ℂ := (2 * Real.pi * I * σ)⁻¹

theorem inverseFreq_bound (h : 1 ≤ |σ|) : ‖inverseFreq σ‖ ≤ 2/(1+|σ|) := by
  have hpos : 0 < |σ| := by linarith
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  simp only [inverseFreq,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I,htwo,mul_one]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg σ)]

theorem recover (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hσ : σ ≠ 0) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x:ℂ)⁻¹ * (y:ℂ)⁻¹ * (inverseFreq σ * 𝓕 (deriv f) (σ*x*y)) =
      𝓕 f (σ*x*y) := by
  have hd := contDiff_infty_iff_deriv.mp hf
  rw [Real.fourier_deriv (hf.continuous.integrable_of_hasCompactSupport hs)
    hd.1 (hd.2.continuous.integrable_of_hasCompactSupport hs.deriv)]
  simp only [smul_eq_mul, inverseFreq, Complex.ofReal_mul]
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  have hσ' : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  field_simp

theorem derivative_cost {p : X → ℝ} {q : Y → ℝ} (hp : band p) (hq : band q)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hσ : 1 ≤ |σ|)
    (h : Cost (fun x y ↦ 𝓕 (deriv f) (σ*p x*q y)) B) :
    Cost (fun x y ↦ 𝓕 f (σ*p x*q y)) (8/(1+|σ|)*B) := by
  have hn := abs_pos.mp (lt_of_lt_of_le zero_lt_one hσ)
  have hw := (h.scale (inverseFreq σ)).weight (fun x ↦ (p x:ℂ)⁻¹) (fun y ↦ (q y:ℂ)⁻¹)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2) hp.inv hq.inv
  simp only [recover hf hs hn (hp.ne _) (hq.ne _)] at hw
  refine hw.mono ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h.nonneg
  linarith [inverseFreq_bound hσ, show (8:ℝ)/(1+|σ|)=4*(2/(1+|σ|)) by ring]

end Separation

end
end
end Cubics
