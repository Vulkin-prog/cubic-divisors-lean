module

public import CubicDivisors.OriginalCubic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separable complex slopes without an auxiliary number field -/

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

/-- The projective index form has three distinct complex slopes. -/
structure Slopes (B C₁ D : ℤ) (r s t : ℂ) : Prop where
  rs : r ≠ s
  rt : r ≠ t
  st : s ≠ t
  form : ∀ u v : ℤ, ((idx B C₁ D u v:ℤ):ℂ) =
    ((u:ℂ)-r*v)*((u:ℂ)-s*v)*((u:ℂ)-t*v)

theorem slopes (h : Anisotropic B C₁ D) : ∃ r s t, Slopes B C₁ D r s t := by
  let G := indexPoly B C₁ D
  let P := (G.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)
  have hg : G.Monic := monic3_monic ..
  have hm : P.Monic := (hg.map _).map _
  have hn : P.natDegree = 3 :=
    ((hg.map _).natDegree_map _).trans ((hg.natDegree_map _).trans (monic3_deg ..))
  have hs := IsAlgClosed.splits P
  obtain ⟨r,s,t,hroots⟩ :=
    Multiset.card_eq_three.mp (hs.natDegree_eq_card_roots.symm.trans hn)
  have he : P.Separable := (index_local h).2.map
  have hd := Polynomial.nodup_roots he
  rw [hroots] at hd
  simp at hd
  refine ⟨r,s,t,hd.1.1,hd.1.2,hd.2,?_⟩
  intro u v
  by_cases hv : v = 0
  · simp [hv,idx];ring
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have hev := hs.eval_eq_prod_roots_of_monic hm ((u:ℂ)/v)
  rw [hroots] at hev
  simp [P,G,indexPoly,monic3,lower] at hev
  unfold idx
  push_cast
  field_simp at hev
  linear_combination hev

end Summation

end
end
end Cubics
