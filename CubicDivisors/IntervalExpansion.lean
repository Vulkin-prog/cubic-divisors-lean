module

public import CubicDivisors.ClassInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row discrepancy written as a sum over complete roots -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

variable {I J : ℕ × ℕ → Span}

/-- The discrepancy for one chosen row and one pair of real intervals. -/
def delta (F : ℤ[X]) (P : ℝ) (β : ℕ → ℕ → ℂ) (m x : ℕ) (I J : Span) :=
  ∑ d ∈ (dyad P).filter (fun d : ℕ => J.contains d), ∑ z ∈ res F (m*d) with z%m=x,
    β d (z%d) * (I.error (m*d) z:ℂ)

def paired (F : ℤ[X]) (M P : ℝ) (α β : ℕ → ℕ → ℂ) (I J : ℕ × ℕ → Span) :=
  ∑ m ∈ dyad M, ∑ x ∈ res F m, α m x * delta F P β m x (I (m,x)) (J (m,x))

def floorLo (J : ℕ × ℕ → Span) (i : ℕ × ℕ) := ⌊(J i).lo⌋₊
def floorHi (J : ℕ × ℕ → Span) (i : ℕ × ℕ) := ⌊(J i).hi⌋₊

def term (α β : ℕ → ℕ → ℂ) (I J : ℕ × ℕ → Span) (i : Triple) :=
  selectWeight α β (floorLo J) (floorHi J) i * ((I (row i)).error (i.m*i.d) i.z:ℂ)

theorem one_row (F : ℤ[X]) (P : ℝ) (α β : ℕ → ℕ → ℂ) (I J : ℕ × ℕ → Span) (m : ℕ) :
    (∑ x ∈ res F m, α m x * delta F P β m x (I (m,x)) (J (m,x))) =
      ∑ d ∈ dyad P, ∑ z ∈ res F (m*d), term α β I J ⟨m,d,z⟩ := by
  simp only [delta,sum_filter (s:=dyad P),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Exchange.dyad_pos hd
  rw [← sum_fiberwise_of_maps_to (s:=res F (m*d)) (t:=res F m) (g:=fun z => z%m)
    (fun z hz => reduce hz (dvd_mul_right ..)) (fun z => term α β I J ⟨m,d,z⟩)]
  refine sum_congr rfl fun x _ => ?_
  rw [Span.contains_nat _ hd']
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have he := (mem_filter.mp hz).2
    simp only [term,selectWeight,row,floorLo,floorHi,he,ite_eq_left h,mul_assoc]
  · rw [mul_zero]
    symm
    refine sum_eq_zero fun z hz => ?_
    have he := (mem_filter.mp hz).2
    simp only [term,selectWeight,row,floorLo,floorHi,he,ite_eq_right h,zero_mul]

theorem paired_eq (F : ℤ[X]) (M P : ℝ) (α β : ℕ → ℕ → ℂ) (I J : ℕ × ℕ → Span) :
    paired F M P α β I J = ∑ i ∈ sources F M P, term α β I J i := by
  simp only [paired,one_row]
  rw [← sum_product',sources,sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_image]
    exact fun _ _ _ _ he => congrArg Triple.z he
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨_,_,hx⟩ := mem_image.mp hx
    obtain ⟨_,_,hy⟩ := mem_image.mp hx'
    exact hne (congrArg (fun r : Triple => (r.m,r.d)) (hx.trans hy.symm))

end Interval

end
end
end Cubics
