module

public import CubicDivisors.SurplusMean
public import CubicDivisors.SliceFormulas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrals along each line of constant total selected mass -/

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

def length (r : ℝ) := min edge (r-edge) - 1/4

theorem split_slice (hr : strand r) :
    splitRange x (r-x) ↔ x ∈ Set.Ioo (1/4) (min edge (r-edge)) := by
  obtain ⟨hl,hu⟩ := hr
  rw [splitRange,Set.mem_Ioo,lt_min_iff,strand]
  constructor
  · rintro ⟨h₁,h₂,h₃,_⟩
    exact ⟨h₁,h₂,by linarith⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact ⟨h₁,h₂,by linarith,by linarith,by linarith,by linarith⟩

theorem mixed_slice (hr : strand r) :
    mixedRange x (r-x) ↔ x ∈ Set.Ioo (11/20) (3/4) := by
  obtain ⟨hl,hu⟩ := hr
  rw [mixedRange,Set.mem_Ioo,strand]
  constructor
  · rintro ⟨h₁,h₂,_⟩;exact ⟨h₁,h₂⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨h₁,h₂,by linarith,by linarith,by linarith,by linarith⟩

theorem split_line (hr : strand r) :
    (∫ x, result splitPair ![x,r-x]) = beta r * length r * height r := by
  have he : (fun x => result splitPair ![x,r-x]) =
      (Set.Ioo (1/4) (min edge (r-edge))).indicator (fun _ => beta r * height r) := by
    funext x
    rw [result,span_two,splitPair]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_cancel,split_slice hr,
      Set.indicator,ite_mul,zero_mul]
  have hl : 0 ≤ min edge (r-edge) - 1/4 := by
    rw [sub_nonneg,le_min_iff];unfold edge
    constructor <;> linarith [hr.1]
  rw [he,integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,
    max_eq_left hl,smul_eq_mul,length]
  ring

theorem mixed_line (hr : strand r) :
    (∫ x, result mixedPair ![x,r-x]) =
      (∫ x in (11/20:ℝ)..(3/4:ℝ), gamma x) * height r := by
  have he : (fun x => result mixedPair ![x,r-x]) =
      (Set.Ioo (11/20) (3/4)).indicator (fun x => gamma x * height r) := by
    funext x
    rw [result,span_two,mixedPair]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_cancel,mixed_slice hr,
      Set.indicator,ite_mul,zero_mul]
  rw [he,integral_indicator measurableSet_Ioo,integral_mul_const,
    intervalIntegral.integral_of_le (by norm_num : (11:ℝ)/20 ≤ 3/4),integral_Ioc_eq_integral_Ioo]

theorem solo_formula :
    reward solo = ∫ r in (3/4:ℝ)..(4/5:ℝ), alpha r * height r := by
  have he : (fun r => result solo (fun _ => r)) =
      (Set.Ioo (3/4) (4/5)).indicator (fun r => alpha r * height r) := by
    funext r
    by_cases hr : strand r
    · rw [result,solo,span_one,ite_eq_left hr,Set.indicator_of_mem (show r ∈ Set.Ioo _ _ from hr)]
    rw [result,solo,ite_eq_right hr,zero_mul,Set.indicator_of_notMem (show r ∉ Set.Ioo _ _ from hr)]
  rw [reward,one_integral,he,integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (3:ℝ)/4 ≤ 4/5),integral_Ioc_eq_integral_Ioo]

theorem two_formula {g : (Fin 2 → ℝ) → ℝ} (h : Test g) (f : ℝ → ℝ)
    (hs : ∀ r, strand r → (∫ x, result g ![x,r-x]) = f r) :
    reward g = ∫ r in (3/4:ℝ)..(4/5:ℝ), f r := by
  have he : (fun r => ∫ x, result g ![x,r-x]) =
      (Set.Ioo (3/4) (4/5)).indicator f := by
    funext r
    by_cases hr : strand r
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioo _ _ from hr)];exact hs r hr
    rw [Set.indicator_of_notMem (show r ∉ Set.Ioo _ _ from hr)]
    have hz (x : ℝ) : result g ![x,r-x] = 0 := by
      have hh : g ![x,r-x] = 0 := by
        by_contra ht
        apply hr
        simpa [span_two] using (h.support _ ht).1
      rw [result,hh,zero_mul]
    simp [hz]
  rw [reward,pair_integral h.integrable_result,he,integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (3:ℝ)/4 ≤ 4/5),integral_Ioc_eq_integral_Ioo]

theorem split_formula : reward splitPair =
    ∫ r in (3/4:ℝ)..(4/5:ℝ), beta r * length r * height r :=
  two_formula split_valid _ fun _ => split_line

theorem mixed_formula : reward mixedPair =
    ∫ r in (3/4:ℝ)..(4/5:ℝ), (∫ x in (11/20:ℝ)..(3/4:ℝ), gamma x) * height r :=
  two_formula mixed_valid _ fun _ => mixed_line

end Charge

end
end
end Cubics
