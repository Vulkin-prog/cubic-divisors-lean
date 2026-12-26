module

public import CubicDivisors.Representative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One fixed pole for all lifts, including common moduli -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

namespace Rep
variable (r : Rep B C D M x H)

/-- A common centre depending on the primitive pair and the modulus alone. -/
def centre (B C u v n : ℤ) := -v.gcdA n * (u^2-B*u*v+C*v^2)

theorem index_unit (hq : (q:ℤ) ∣ r.core) : IsCoprime r.v (q:ℤ) :=
  (index_coprime r.primitive B C D).symm.of_isCoprime_of_dvd_right hq

theorem pole (hM : (M:ℤ) ≠ 0) (hq : (q:ℤ) ∣ r.core) (hz : x ≡ z [ZMOD (M:ℤ)]) :
    (q:ℤ) ∣ (r.t-r.l*centre B C r.u r.v q)*r.k z - r.e*r.v*r.g := by
  have hw : r.v*r.v.gcdA q + (q:ℤ)*r.v.gcdB q = 1 := by
    rw [← Int.gcd_eq_gcd_ab,Int.isCoprime_iff_gcd_eq_one.mp (r.index_unit hq)]
    rfl
  refine shared_pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r.pos.ne' hM
    (r.short_at hz) (r.root_at hz) r.norm (r.exact_k hz) hq ?_ hw
  refine ⟨r.v.gcdB q * (r.u^2-B*r.u*r.v+C*r.v^2),?_⟩
  unfold centre
  linear_combination -(r.u^2-B*r.u*r.v+C*r.v^2)*hw

theorem numerator_unit (hM : (M:ℤ) ≠ 0) (hq : (q:ℤ) ∣ r.core)
    (hg : IsCoprime r.g (q:ℤ)) : IsCoprime (r.e*r.v*r.g) (q:ℤ) :=
  ((hg.of_isCoprime_of_dvd_left ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
    (r.e_sq hM))).mul_left (r.index_unit hq)).mul_left hg

theorem denom_unit (hM : (M:ℤ) ≠ 0) (hq : (q:ℤ) ∣ r.core)
    (hg : IsCoprime r.g (q:ℤ)) :
    IsCoprime (r.t-r.l*centre B C r.u r.v q) (q:ℤ) := by
  obtain ⟨d,hd⟩ := r.pole hM hq (Int.ModEq.refl x)
  have hc := (r.numerator_unit hM hq hg).add_mul_left_left d
  rw [← hd,add_sub_cancel] at hc
  exact hc.of_mul_left_left

end Rep

end Lattice

end
end
end Cubics
