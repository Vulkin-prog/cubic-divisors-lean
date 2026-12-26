module

public import CubicDivisors.MonicCubic
public import CubicDivisors.FromRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From any irreducible cubic in the article to a monic polynomial and a scaled root -/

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

/-- No hypothesis on content, discriminant or leading sign. -/
structure Cubic (F : ℤ[X]) : Prop where
  degree : F.natDegree = 3
  irred : Irreducible (F.map (Int.castRingHom ℚ))

def lead (F : ℤ[X]) := F.coeff 3
def quad (F : ℤ[X]) := F.coeff 2
def lin (F : ℤ[X]) := lead F * F.coeff 1
def const (F : ℤ[X]) := lead F ^ 2 * F.coeff 0

namespace Cubic
variable (hf : Cubic F)
include hf

theorem leading : lead F ≠ 0 := by
  have hn : F ≠ 0 := by
    intro he
    have := hf.degree
    simp [he] at this
  rw [lead,← hf.degree,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hn

theorem local_bound : Local F := ⟨by rw [hf.degree];decide,hf.irred.separable⟩

theorem no_root (x : ℚ) : (F.map (Int.castRingHom ℚ)).eval x ≠ 0 := by
  have hd : (F.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),hf.degree]
  have hr := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega : 2 ≤ (F.map (Int.castRingHom ℚ)).natDegree) hd.le).mp hf.irred
  intro hx
  have ht := (Polynomial.mem_roots hf.irred.ne_zero).mpr (show
    (F.map (Int.castRingHom ℚ)).IsRoot x from hx)
  simp [hr] at ht

theorem anisotropic : Anisotropic (quad F) (lin F) (const F) := by
  intro r he
  apply hf.no_root (r/lead F)
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,hf.degree]
  norm_num [Finset.sum_range_succ]
  unfold cubic lin const quad at he
  push_cast at he
  have h : (lead F:ℚ) ≠ 0 := by exact_mod_cast hf.leading
  unfold lead at he h ⊢
  field_simp
  linear_combination he

theorem normalize (z : ℤ) :
    cubic (quad F) (lin F) (const F) (lead F*z) = lead F^2 * F.eval z := by
  rw [Polynomial.eval_eq_sum_range,hf.degree]
  norm_num [sum_range_succ]
  unfold cubic lin const quad lead
  ring

theorem from_res (hz : z ∈ res F m) :
    (m:ℤ) ∣ cubic (quad F) (lin F) (const F) (lead F*z) := by
  rw [hf.normalize]
  exact dvd_mul_of_dvd_right (mem_res.mp hz).2 _

theorem choose_rep (hH : 2 ≤ H) (h₁ : H^3 < m) (h₂ : (m:ℝ) ≤ 2*H^3)
    (hx : x ∈ res F m) :
    Nonempty (Rep (quad F) (lin F) (const F) m (lead F*x) H) :=
  representative hf.anisotropic hH h₁ h₂ (hf.from_res hx)

end Cubic

end Summation

end
end
end Cubics
