module

public import CubicDivisors.FactorialSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the extra prime by a finite bijection -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

open MeasureTheory Mesh
variable {P A B' D : Finset ℕ} {v u : Fin k → ℕ} {G J : (Fin k → ℝ) → ℝ}
variable {z : Fin k → ℝ} {w : (Fin k → ℕ) → ℝ}

def fresh (P : Finset ℕ) (v : Fin k → ℕ) := P \ univ.image v

theorem mem_fresh : p ∈ fresh P v ↔ p ∈ P ∧ ∀ i, v i ≠ p := by
  simp [fresh,mem_image]

theorem cons_picks :
    (Fin.cons p v : Fin (k+1) → ℕ) ∈ picks _ P ↔ v ∈ picks _ P ∧ p ∈ fresh P v := by
  rw [mem_picks,mem_picks,mem_fresh,Fin.forall_fin_succ,Fin.cons_injective_iff]
  simp only [Fin.cons_zero,Fin.cons_succ,Set.mem_range,not_exists]
  tauto

theorem split_picks (P : Finset ℕ) (w : (Fin (k+1) → ℕ) → ℝ) :
    ∑ v ∈ picks _ P, w v =
      ∑ v ∈ picks _ P, ∑ p ∈ fresh P v, w (Fin.cons p v) := by
  rw [sum_sigma']
  refine sum_bij' (fun v _ => ⟨Fin.tail v,v 0⟩) (fun u _ => Fin.cons u.2 u.1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_sigma]
    exact cons_picks.mp (by rwa [Fin.cons_self_tail])
  · intro u hu
    exact cons_picks.mpr (mem_sigma.mp hu)
  · exact fun v _ => Fin.cons_self_tail v
  · intro u _
    simp
  · intro v _
    rw [Fin.cons_self_tail]

theorem picks_one (P : Finset ℕ) (w : (Fin 1 → ℕ) → ℝ) :
    ∑ v ∈ picks _ P, w v = ∑ p ∈ P, w (fun _ => p) := by
  refine sum_bij' (fun v _ => v 0) (fun p _ _ => p) ?_ ?_ ?_ ?_ ?_
  · exact fun v hv => (mem_picks.mp hv).1 _
  · exact fun p hp => mem_picks.mpr ⟨fun _ => hp,fun _ _ _ => Subsingleton.elim _ _⟩
  · intro v _
    ext i
    exact congrArg v (Subsingleton.elim _ _)
  · exact fun _ _ => rfl
  · intro v _
    congr 1;ext i; exact congrArg v (Subsingleton.elim _ _)

theorem picks_two (P : Finset ℕ) (w : (Fin 2 → ℕ) → ℝ) :
    ∑ v ∈ picks _ P, w v = ∑ x ∈ P, ∑ y ∈ P.erase x, w ![x,y] := by
  rw [split_picks,picks_one]
  simp only [fresh,image_const,univ_nonempty,sdiff_singleton_eq_erase]
  have he (x y : ℕ) : (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → ℕ) = ![x,y] := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [show j = 0 from Subsingleton.elim _ _];rfl
  simp only [he]
  apply sum_comm'
  intro x y
  simp only [mem_erase]
  grind

end Mass

end
end
end Cubics
