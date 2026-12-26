module

public import CubicDivisors.Seed
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting off the full prime powers on a prescribed support -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {n d p b r D : ℕ}

/-- Only primes dividing `d` may divide `b`. -/
def On (b d : ℕ) := ∃ i : ℕ, b ∣ d^i

theorem On.trans (h : On b d) (hd : On d D) : On b D := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hd
  exact ⟨j*i, by rw [pow_mul]; exact hi.trans (pow_dvd_pow_of_dvd hj i)⟩

theorem On.prime (h : On b d) (hp : p.Prime) (hb : p ∣ b) : p ∣ d := by
  obtain ⟨i,hi⟩ := h
  exact hp.dvd_of_dvd_pow (hb.trans hi)

theorem On.coprime (h : On b d) (hc : p.Coprime d) : p.Coprime b := by
  obtain ⟨i,hi⟩ := h
  exact (hc.pow_right i).of_dvd_right hi

theorem On.mul (h : On b d) (hr : On r d) : On (b*r) d := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hr
  exact ⟨i+j, by rw [pow_add]; exact mul_dvd_mul hi hj⟩

theorem on_of_dvd (h : b ∣ d) : On b d := ⟨1,by simpa⟩

/-- `n=b*p` with all the prime factors shared with `d` placed in `b`. -/
structure Split (n d b p : ℕ) : Prop where
  product : n = b*p
  onPart : On b d
  rest : p.Coprime d

theorem exists_split (hn : 0 < n) (d : ℕ) : ∃ b p, Split n d b p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Coprime d
    · exact ⟨1,n,one_mul n |>.symm,on_of_dvd (one_dvd _),h⟩
    obtain ⟨r,hr,hrn,hrd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨w,rfl⟩ := hrn
    have hw : 0 < w := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hs : w < r*w := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hw
    obtain ⟨b,p,hb⟩ := ih w hs hw
    exact ⟨r*b,p,by rw [hb.product, mul_assoc],(on_of_dvd hrd).mul hb.onPart,hb.rest⟩

namespace Split

theorem sep (h : Split n d b p) : p.Coprime b := h.onPart.coprime h.rest

theorem captures (h : Split n d b p) (hr : On r d) (hrn : r ∣ n) : r ∣ b :=
  (hr.coprime h.rest).symm.dvd_of_dvd_mul_right (h.product ▸ hrn)

theorem unique {b' p' : ℕ} (h : Split n d b p) (h' : Split n d b' p')
    (hn : 0 < n) : b = b' ∧ p = p' := by
  have he : b = b' := Nat.dvd_antisymm
    (h'.captures h.onPart (h.product.symm ▸ dvd_mul_right b p))
    (h.captures h'.onPart (h'.product.symm ▸ dvd_mul_right b' p'))
  subst b'
  exact ⟨rfl,mul_left_cancel₀ (left_ne_zero_of_mul
    (show b*p ≠ 0 by rw [← h.product];exact hn.ne')) (h.product.symm.trans h'.product)⟩

end Split

end Lattice

end
end
end Cubics
