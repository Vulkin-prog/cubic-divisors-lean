module

public import CubicDivisors.Seed
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two projective identities for a cubic norm -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

def homog (B C D u v : ℤ) := u^3 + B*u^2*v + C*u*v^2 + D*v^3

def Anisotropic (B C D : ℤ) : Prop :=
  ∀ r : ℚ, cubic (B:ℚ) C D r ≠ 0

theorem homog_ne (h : Anisotropic B C D) (hne : u ≠ 0 ∨ v ≠ 0) :
    homog B C D u v ≠ 0 := by
  by_cases hv : v = 0
  · have hu := hne.resolve_right (not_not.mpr hv)
    simp [homog,hv,hu]
  intro hx
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  apply h ((u:ℚ) / v)
  have he : (homog B C D u v:ℚ) = 0 := by exact_mod_cast hx
  rw [homog] at he
  push_cast at he
  rw [cubic]
  field_simp
  linear_combination he

theorem index_homog (B C D u v : ℤ) :
    idx B C D u v = homog B C D (u-B*v) v := by
  unfold idx homog
  ring

theorem index_ne (h : Anisotropic B C D) (hne : u ≠ 0 ∨ v ≠ 0) :
    idx B C D u v ≠ 0 := by
  rw [index_homog]
  apply homog_ne h
  by_cases hv : v = 0
  · exact Or.inl (by simpa [hv] using hne)
  exact Or.inr hv

/-- Homogenizing the cubic at the two linear forms gives an exact product. -/
theorem binary_norm (B C D u v t : ℤ) :
    homog B C D (linZ B D u v t) (poleV B C u v t) =
      idx B C D u v * normA B C D u v t := by
  unfold homog linZ poleV idx normA
  ring

theorem linear_index (B C D u v t : ℤ) :
    (u-B*v)*poleV B C u v t - v*linZ B D u v t = idx B C D u v := by
  unfold poleV linZ idx
  ring

theorem norm_ne (h : Anisotropic B C D) (hne : u ≠ 0 ∨ v ≠ 0) (t : ℤ) :
    normA B C D u v t ≠ 0 := by
  have hlin : linZ B D u v t ≠ 0 ∨ poleV B C u v t ≠ 0 := by
    by_contra! hzero
    apply index_ne h hne
    rw [← linear_index B C D u v t,hzero.1,hzero.2]
    ring
  intro hn
  apply homog_ne h hlin
  rw [binary_norm,hn,mul_zero]

end Lattice

end
end
end Cubics
