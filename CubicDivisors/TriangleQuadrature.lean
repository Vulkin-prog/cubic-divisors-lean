module

public import CubicDivisors.CubicQuadrature
public import CubicDivisors.TableSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact integrals across the two affine sides -/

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

theorem triangle_quad {f : ℝ → ℝ} (hc : Continuous f) (A B C D E H : ℝ)
    (h₁ : ∀ r ≤ (24:ℝ)/31, f r = (A*r+B)*(C*r+D)*height r)
    (h₂ : ∀ r ≥ (24:ℝ)/31, f r = (A*r+B)*(E*r+H)*height r) :
    (∫ r in (3/4:ℝ)..(4/5:ℝ), f r) =
      quadrature (3/4) (24/31) f + quadrature (24/31) (4/5) f := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (3/4) (24/31)) (hc.intervalIntegrable (24/31) (4/5))]
  congr 1
  · apply quadrature_on (by norm_num) A B C D (4/9) (-3/9)
    intro r hr
    rw [h₁ _ hr.2,height,min_eq_left (by linarith [hr.2])]
    ring
  · apply quadrature_on (by norm_num) A B E H (-5/12) (4/12)
    intro r hr
    rw [h₂ _ hr.1,height,min_eq_right (by linarith [hr.1])]
    ring

theorem solo_value : reward solo = 3304000/11828640519 := by
  rw [solo_formula]
  have hc : Continuous (fun r => alpha r * height r) := by unfold alpha height;fun_prop
  rw [triangle_quad hc (-16/(111/40)^3) (8*(3*(111/40)-4)/(111/40)^3) 0 1 0 1
    (fun r _ => by unfold alpha; ring) (fun r _ => by unfold alpha;ring)]
  norm_num [quadrature,height,alpha,min_def]

theorem split_value : reward splitPair = 1409279200/15577443367929 := by
  rw [split_formula]
  have hc : Continuous (fun r => beta r * length r * height r) := by
    unfold beta length height;fun_prop
  rw [triangle_quad hc (-162/(111/40)^4) (54*(4*(111/40)-6)/(111/40)^4)
    1 (-edge-1/4) 0 (edge-1/4) ?_ ?_]
  · norm_num [quadrature,beta,length,height,edge,min_def]
  · intro r hr
    have hh : r-edge ≤ edge := by unfold edge;linarith
    rw [length,min_eq_right hh]
    unfold beta;ring
  · intro r hr
    have hh : edge ≤ r-edge := by unfold edge;linarith
    rw [length,min_eq_left hh]
    unfold beta;ring

theorem gamma_integral : (∫ x in (11/20:ℝ)..(3/4:ℝ), gamma x) = 172800/1442897 := by
  rw [quadrature_on (by norm_num : (11:ℝ)/20 ≤ 3/4)
    (-324/(113/20)^4) (108*(4*(113/20)-15)/(113/20)^4) 0 1 0 1
    (f:=gamma) (fun x _ => by unfold gamma;ring)]
  norm_num [quadrature,gamma]

theorem mixed_value : reward mixedPair = 1440/44729807 := by
  rw [mixed_formula,gamma_integral]
  have hc : Continuous (fun r => (172800/1442897) * height r) := by unfold height;fun_prop
  rw [triangle_quad hc 0 (172800/1442897) 0 1 0 1
    (fun r _ => by ring) (fun r _ => by ring)]
  norm_num [quadrature,height,min_def]

end Charge

end
end
end Cubics
