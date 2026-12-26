module

public import CubicDivisors.MonicCounts
public import CubicDivisors.FrameUnits
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm polynomial and the primitive index polynomial -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

open scoped Polynomial
open PolynomialVisits

variable {F : ℤ[X]} {x y z i j k : ℕ}

variable {a B C₁ D u v t : ℤ}

open Polynomial (X)

def lower (B C₁ D : ℤ) := Polynomial.C B * X^2 + Polynomial.C C₁*X + Polynomial.C D

def monic3 (B C₁ D : ℤ) : ℤ[X] := X^3 + lower B C₁ D

theorem lower_degree (B C₁ D : ℤ) : (lower B C₁ D).degree < (↑(3:ℕ) : WithBot ℕ) := by
  have he : (lower B C₁ D).natDegree ≤ 2 := by
    refine Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow _).le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp
  exact (Polynomial.degree_le_natDegree (p := lower B C₁ D)).trans_lt (by exact_mod_cast (show (lower B C₁ D).natDegree < 3 from Nat.lt_succ_iff.mpr he))

theorem monic3_monic (B C₁ D : ℤ) : (monic3 B C₁ D).Monic :=
  Polynomial.monic_X_pow_add (lower_degree ..)

theorem monic3_deg (B C₁ D : ℤ) : (monic3 B C₁ D).natDegree = 3 := by
  rw [monic3,Polynomial.natDegree_add_eq_left_of_degree_lt,Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact lower_degree ..

theorem monic3_eval (B C₁ D t : ℤ) : (monic3 B C₁ D).eval t = cubic B C₁ D t := by
  simp [monic3,lower,cubic,add_assoc]

theorem monic3_map (B C₁ D : ℤ) (t : ℚ) :
    ((monic3 B C₁ D).map (Int.castRingHom ℚ)).eval t = cubic (B:ℚ) C₁ D t := by
  simp [monic3,lower,cubic,add_assoc]

def indexPoly (B C₁ D : ℤ) := monic3 (-2*B) (B^2+C₁) (D-B*C₁)

theorem index_eval (B C₁ D u : ℤ) :
    (indexPoly B C₁ D).eval u = idx B C₁ D u 1 := by
  rw [indexPoly,monic3_eval,cubic,idx]
  ring

theorem index_local (h : Anisotropic B C₁ D) : Local (indexPoly B C₁ D) := by
  have hd : (indexPoly B C₁ D).natDegree = 3 := monic3_deg ..
  refine ⟨by omega,Irreducible.separable
    (Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_)⟩
  · rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),hd]
    decide
  · intro r hr
    apply h (r-B)
    rw [Polynomial.IsRoot,indexPoly,monic3_map,cubic] at hr
    push_cast at hr
    unfold cubic
    linear_combination hr

def normPoly (B C₁ D u v : ℤ) :=
  monic3 (B*u - B^2*v + 2*C₁*v) (C₁*u^2 - B*C₁*u*v + 3*D*u*v + C₁^2*v^2 - 2*B*D*v^2)
    (D*u^3 - B*D*u^2*v + C₁*D*u*v^2 - D^2*v^3)

theorem norm_eval (B C₁ D u v t : ℤ) :
    (normPoly B C₁ D u v).eval t = normA B C₁ D u v t := by
  rw [normPoly,monic3_eval,cubic,normA]
  ring

end Summation

end
end
end Cubics
