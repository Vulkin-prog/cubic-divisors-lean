module

public import CubicDivisors.Content
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded lattice representative and its exact quotient on the whole residue class -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m g l s : ℤ}
variable {H : ℝ} {M q : ℕ}

/-- The residue `x` already incorporates the leading coefficient.
Here `u,v` are the primitive coordinates. -/
structure Rep (B C D : ℤ) (M : ℕ) (x : ℤ) (H : ℝ) where
  t : ℤ
  u : ℤ
  v : ℤ
  l : ℤ
  g : ℤ
  pos : 0 < l
  primitive : IsCoprime u v
  short : Short M x H t (l*u) (l*v)
  nz : g ≠ 0
  norm : normA B C D (l*u) (l*v) t = g * M
  root : (M : ℤ) ∣ cubic B C D x

theorem representative (h : Anisotropic B C D) (hH : 2 ≤ H)
    (hM : H^3 < M) (hm : (M:ℝ) ≤ 2*H^3) (hf : (M:ℤ) ∣ cubic B C D x) :
    Nonempty (Rep B C D M x H) := by
  obtain ⟨t,u,v,ht⟩ := short hH hM hm x
  obtain ⟨g,hg⟩ := norm_dvd ht.congr hf
  have hn := norm_ne h ht.nz t
  rw [hg] at hn
  obtain ⟨l,r,s,hp,rfl,rfl,hrs⟩ := primitive ht.nz
  exact ⟨⟨t,r,s,l,g,hp,hrs,ht,right_ne_zero_of_mul hn,hg.trans (mul_comm ..),hf⟩⟩

namespace Rep
variable (r : Rep B C D M x H)

def e : ℤ := r.l.gcd M

def Q := idx B C D (r.l*r.u) (r.l*r.v)
def core := idx B C D r.u r.v
def W := cramerW B C D (r.l*r.u) (r.l*r.v) r.t

theorem scale : r.Q = r.l^3 * r.core := scale_idx ..

theorem Q_ne (h : Anisotropic B C D) : r.Q ≠ 0 := index_ne h r.short.nz

theorem core_ne (h : Anisotropic B C D) : r.core ≠ 0 :=
  right_ne_zero_of_mul (r.scale ▸ r.Q_ne h : r.l^3 * r.core ≠ 0)

theorem e_pos : 0 < r.e := by
  unfold e
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (M:ℤ) r.pos.ne'

theorem e_left : r.e ∣ r.l := Int.gcd_dvd_left ..
theorem e_right : r.e ∣ (M:ℤ) := Int.gcd_dvd_right ..

theorem e_sq (hM : (M:ℤ) ≠ 0) : r.e^2 ∣ r.g :=
  content_square hM r.e_pos.ne' r.e_left r.e_right r.short.congr r.root r.norm

include r in
theorem root_at (hz : x ≡ z [ZMOD (M:ℤ)]) : (M:ℤ) ∣ cubic B C D z :=
  Int.modEq_zero_iff_dvd.mp ((cubic_congr hz B C D).symm.trans
    (Int.modEq_zero_iff_dvd.mpr r.root))

theorem short_at (hz : x ≡ z [ZMOD (M:ℤ)]) :
    (M:ℤ) ∣ r.t - point (r.l*r.u) (r.l*r.v) z :=
  Int.modEq_iff_dvd.mp ((point_congr hz _ _).symm.trans
    (Int.modEq_iff_dvd.mpr r.short.congr))

def k (z : ℤ) : ℤ := r.e * (r.Q * z - r.W) / (r.l*M)

theorem exact_k (hz : x ≡ z [ZMOD (M:ℤ)]) :
    r.l*M*r.k z = r.e * (r.Q * z - r.W) := by
  obtain ⟨j,hj⟩ := integer_k (r.short_at hz) (r.root_at hz)
  exact Int.mul_ediv_cancel' ⟨j,hj.symm⟩

end Rep

end Lattice

end
end
end Cubics
