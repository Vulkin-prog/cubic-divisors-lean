module

public import CubicDivisors.AreaEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing of primitive directions with a common residue class -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {x y : ℤ × ℤ} {u u' v v' z : ℤ} {J : ℕ}

def dir (x : ℤ × ℤ) := (x.1:ℝ) / x.2

theorem primitive_unique (hx : IsCoprime u v) (hy : IsCoprime u' v')
    (hv : v ≠ 0) (hv' : v' ≠ 0) (hs : 0 < v ↔ 0 < v') (he : u*v' = u'*v) :
    u = u' ∧ v = v' := by
  have hd : v ∣ v' := hx.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left v u' : v ∣ u*v')
  have hd' : v' ∣ v := hy.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left v' u : v' ∣ u'*v)
  have hn := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hd) (Int.natAbs_dvd_natAbs.mpr hd')
  have hh : v = v' := by omega
  subst v'
  exact ⟨mul_right_cancel₀ hv he,rfl⟩

theorem projective_gap (hx : IsCoprime x.1 x.2) (hy : IsCoprime y.1 y.2)
    (hv : x.2 ≠ 0) (hv' : y.2 ≠ 0) (hs : 0 < x.2 ↔ 0 < y.2)
    (h₁ : x.1 ≡ z*x.2 [ZMOD (d:ℤ)]) (h₂ : y.1 ≡ z*y.2 [ZMOD (d:ℤ)])
    (hb : |(x.2:ℝ)| ≤ 2*U) (hb' : |(y.2:ℝ)| ≤ 2*U) (hu : 0 < U)
    (hne : x ≠ y) : (d:ℝ)/(4*U^2) ≤ |dir x-dir y| := by
  have hi : x.1*y.2 ≠ y.1*x.2 := by
    intro he
    obtain ⟨h,h'⟩ := primitive_unique hx hy hv hv' hs he
    exact hne (Prod.ext h h')
  have hc : x.1*y.2 ≡ y.1*x.2 [ZMOD (d:ℤ)] := by
    exact (h₁.mul_right _).trans ((show z*x.2*y.2 = z*y.2*x.2 by ring) ▸
      (h₂.mul_right _).symm)
  have hg := apart ((ZMod.intCast_eq_intCast_iff ..).mpr hc) hi
  rw [Int.cast_mul,Int.cast_mul] at hg
  have ha : (x.2:ℝ) ≠ 0 := by exact_mod_cast hv
  have ha' : (y.2:ℝ) ≠ 0 := by exact_mod_cast hv'
  rw [dir,dir,div_sub_div _ _ ha ha',abs_div,abs_mul]
  have hw : |(x.2:ℝ)| * |(y.2:ℝ)| ≤ 4*U^2 :=
    (mul_le_mul hb hb' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [mul_comm (x.2:ℝ) (y.1:ℝ)]
  exact div_le_div₀ (abs_nonneg _) hg (by positivity) hw

def shell (n : ℕ) := 2 ^ Nat.log 2 n

theorem shell_pos (n : ℕ) : 0 < shell n := pow_pos (by decide) _

theorem shell_on (n : ℕ) : On (shell n) 2 := ⟨_,dvd_refl _⟩

theorem shell_le (hn : 0 < n) : shell n ≤ n := Nat.pow_log_le_self _ hn.ne'

theorem le_shell (n : ℕ) : n ≤ 2*shell n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ',← show shell n = 2 ^ Nat.log 2 n from rfl] at h
  exact h.le

theorem dir_near {r : ℝ} (ht : 0 < T) (hk : 0 ≤ K) (hu : 0 < U)
    (hv : U ≤ |(x.2:ℝ)|)
    (h : |(x.1:ℝ)-r*x.2| ≤ K*width T |(x.2:ℝ)|) :
    |dir x-r| ≤ K*T^2/U^2 := by
  have hp := hu.trans_le hv
  rw [dir,div_sub' (abs_pos.mp hp),abs_div,mul_comm (x.2:ℝ)]
  calc
    _ ≤ K*width T |(x.2:ℝ)| / |(x.2:ℝ)| := div_le_div_of_nonneg_right h hp.le
    _ ≤ K*T^2/|(x.2:ℝ)|^2 := by
      unfold width
      field_simp
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hu.le hv _)

end Summation

end
end
end Cubics
