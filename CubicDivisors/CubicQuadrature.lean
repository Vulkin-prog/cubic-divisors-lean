module

public import CubicDivisors.TestGain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact quadrature for three affine factors on each side of the triangle -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Charge

open Cubics.Mass
open Filter MeasureTheory
open scoped Topology
variable {Z Y T R x y a b r s u t c X C : ℝ} {P Q : Finset ℕ}
variable {p q m k : ℕ} {v : Fin k → ℕ} {G : (Fin k → ℝ) → ℝ}

open Cubics.Mesh Cubics.Summation
open scoped Polynomial
variable {F : ℤ[X]} {z : Fin k → ℝ} {w : Fin (k+1) → ℝ}

def quadrature (a b : ℝ) (g : ℝ → ℝ) :=
  (b-a)/6 * (g a + 4*g ((a+b)/2) + g b)

theorem quad_polynomial (a b A B C D : ℝ) :
    (∫ x in a..b, A*x^3 + B*x^2 + C*x + D) =
      quadrature a b (fun x => A*x^3 + B*x^2 + C*x + D) := by
  have h₃ : IntervalIntegrable (fun x : ℝ => A*x^3) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => B*x^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₁ : IntervalIntegrable (fun x : ℝ => C*x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add ((h₃.add h₂).add h₁) intervalIntegrable_const,
    intervalIntegral.integral_add (h₃.add h₂) h₁,intervalIntegral.integral_add h₃ h₂,
    intervalIntegral.integral_const_mul C (fun x => x),integral_id]
  simp only [quadrature,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_const,smul_eq_mul]
  push_cast
  ring

theorem quad_factors (a b A B C D E H : ℝ) :
    (∫ x in a..b, (A*x+B)*(C*x+D)*(E*x+H)) =
      quadrature a b (fun x => (A*x+B)*(C*x+D)*(E*x+H)) := by
  have he : (fun x : ℝ => (A*x+B)*(C*x+D)*(E*x+H)) =
      (fun x => (A*C*E)*x^3+(A*C*H+(A*D+B*C)*E)*x^2+
        ((A*D+B*C)*H+B*D*E)*x+B*D*H) := by funext x;ring
  rw [he]
  exact quad_polynomial ..

theorem quadrature_on {f : ℝ → ℝ} (hab : a ≤ b) (A B C D E H : ℝ)
    (hf : ∀ x ∈ Set.Icc a b, f x = (A*x+B)*(C*x+D)*(E*x+H)) :
    (∫ x in a..b, f x) = quadrature a b f := by
  have he := intervalIntegral.integral_congr (μ:=volume) (f:=f)
    (g:=fun x => (A*x+B)*(C*x+D)*(E*x+H))
    (by rw [Set.uIcc_of_le hab];exact hf)
  rw [he,quad_factors,quadrature,quadrature,hf a ⟨le_rfl,hab⟩,
    hf _ ⟨by linarith,by linarith⟩,hf b ⟨hab,le_rfl⟩]

end Charge

end
end
end Cubics
