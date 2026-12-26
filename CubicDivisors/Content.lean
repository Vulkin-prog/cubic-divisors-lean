module

public import CubicDivisors.IntegerNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the content without losing information at common primes -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

theorem primitive (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ (l r s : ℤ), 0 < l ∧ u = l*r ∧ v = l*s ∧ IsCoprime r s := by
  let d := u.gcd v
  have hd : 0 < d := h.elim (Int.gcd_pos_of_ne_zero_left v)
    (Int.gcd_pos_of_ne_zero_right u)
  obtain ⟨r,hu⟩ := Int.gcd_dvd_left u v
  obtain ⟨s,hv⟩ := Int.gcd_dvd_right u v
  refine ⟨d,r,s,by positivity,hu,hv,Int.isCoprime_iff_gcd_eq_one.mpr ?_⟩
  have he : d = d*(r.gcd s) := calc
    d = ((d:ℤ)*r).gcd ((d:ℤ)*s) := congrArg₂ Int.gcd hu hv
    _ = _ := by rw [Int.gcd_mul_left,Int.natAbs_natCast]
  exact Nat.eq_of_mul_eq_mul_left hd (by simpa using he.symm)

theorem index_coprime (h : IsCoprime u v) (B C D : ℤ) :
    IsCoprime (idx B C D u v) v := by
  have he : idx B C D u v =
      u^3 + (-2*B*u^2 + (B^2+C)*u*v + (D-B*C)*v^2)*v := by unfold idx; ring
  rw [he]
  exact (h.pow_left).add_mul_right_left _

theorem content_square (hm : m ≠ 0) (he : e ≠ 0)
    (hel : e ∣ l) (hem : e ∣ m) (hl : m ∣ t - point (l*u) (l*v) x)
    (hf : m ∣ cubic B C D x)
    (ha : normA B C D (l*u) (l*v) t = g*m) : e^2 ∣ g := by
  obtain ⟨l',rfl⟩ := hel
  obtain ⟨m',rfl⟩ := hem
  rw [mul_assoc, mul_assoc e l' v, scale_point] at hl
  have het : e ∣ t := by
    exact (dvd_sub_left (dvd_mul_right e _)).mp (dvd_trans (dvd_mul_right e m') hl)
  obtain ⟨t',rfl⟩ := het
  rw [← mul_sub] at hl
  have hl' := (mul_dvd_mul_iff_left he).mp hl
  obtain ⟨z,hz⟩ := norm_dvd hl' (dvd_trans (dvd_mul_left m' e) hf)
  rw [mul_assoc, mul_assoc e l' v, scale_norm, hz] at ha
  exact ⟨z,mul_right_cancel₀ hm (ha.symm.trans (by ring))⟩

theorem multiply_gcd {n : ℤ} (hl : l ∣ n) (hm : m ∣ n) :
    l*m ∣ (l.gcd m : ℤ)*n := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hm
  rw [Int.gcd_eq_gcd_ab,add_mul]
  apply dvd_add
  · rw [hj]
    exact ⟨l.gcdA m * j,by ring⟩
  · rw [hi]
    exact ⟨l.gcdB m * i,by ring⟩

theorem integer_k (hl : m ∣ t-point (l*u) (l*v) x) (hf : m ∣ cubic B C D x) :
    ∃ k : ℤ, l*m*k = (l.gcd m : ℤ) *
      (idx B C D (l*u) (l*v) * x - cramerW B C D (l*u) (l*v) t) := by
  have hd : l ∣ idx B C D (l*u) (l*v) * x - cramerW B C D (l*u) (l*v) t := by
    rw [scale_idx]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)) _) _) (dvd_cramer ..)
  obtain ⟨k,hk⟩ := multiply_gcd hd (cramer_dvd hl hf)
  exact ⟨k,hk.symm⟩

end Lattice

end
end
end Cubics
