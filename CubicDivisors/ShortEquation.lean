module

public import CubicDivisors.ShortCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The larger period suffices to keep both factors nonzero -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

structure Short (q N : ℕ) (B j : ℤ) (l : ZMod q) (b A C : ℤ) : Prop where
  big : 2 * (common q j:ℝ) ≤ scale q N
  active : (b:ZMod q) * j ≠ 0
  first : (A:ZMod q) = b * ((j:ZMod q)^2*l)
  second : (C:ZMod q) = b * (j*(l*B-1))
  shortA : |(A:ℝ)| * (N * scale q N) ≤ 2*q*common q j
  shortC : |(C:ℝ)| * scale q N ≤ 2*q

include hq hN in
theorem short_exists (hm : 2*(common q j:ℝ) ≤ scale q N) (B : ℤ) (l : ZMod q) :
    ∃ b A C, Short q N B j l b A C := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hv,hw,heq⟩ := box_scales hq hN hm
  obtain ⟨b,A,C,hb,hb',ha,hc,ea,ec⟩ := coefficients ((j:ZMod q)^2*l)
    ((j:ZMod q)*(l*(B:ZMod q)-1)) hv hw heq
  rw [←mul_div_assoc] at ea
  have hp := common_pos hq j
  refine ⟨b,A,C,hm,?_,ha,hc,(div_le_iff₀ (by positivity)).mp ea,ec⟩
  intro he
  rw [mul_comm] at he
  have hd := (period_cancel hq j b).mp he
  exact (not_le_of_gt hb') (Nat.le_of_dvd (by omega)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd))

def constantAt (A C : ℤ) (p : ℕ × ℕ) :=
  -(A*p.1*p.2 + C*((p.1:ℤ)+p.2))

theorem factor_constant (A C : ℤ) (p : ℕ × ℕ) :
    (A*p.1+C)*(A*p.2+C) = C^2 - A*constantAt A C p :=
  factor _ _ _ _ _ (add_neg_cancel _)

theorem slice_swap (h : p ∈ sliceAt q N B j l) :
    p.swap ∈ sliceAt q N B j l := by
  obtain ⟨⟨hx,hy⟩,he⟩ := slice_mem.mp h
  exact slice_mem.mpr ⟨⟨hy,hx⟩,(add_comm _ _).trans he⟩

namespace Short

variable (s : Short q N B j l c A C)

include s

theorem unit_factor (h : p ∈ sliceAt q N B j l) :
    (A:ZMod q)*p.1+C ≠ 0 := by
  have hx := (kept_mem.mp (slice_mem.mp h).1.1).2
  have he := inv_relation h
  rw [s.first,s.second]
  intro ha
  apply s.active
  apply hx.mul_left_eq_zero.mp
  unfold linear at *
  linear_combination (B+j*(p.2:ZMod q))*ha - c*(j:ZMod q)*he

theorem nonzero (h : p ∈ sliceAt q N B j l) : A*p.1+C ≠ 0 := by
  intro he
  apply s.unit_factor h
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) he

theorem constant_mod (h : p ∈ sliceAt q N B j l) :
    (constantAt A C p:ZMod q) = c*(l*B^2-2*B) := by
  have he := inv_relation h
  unfold linear at he
  simp only [constantAt,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,s.first,s.second]
  linear_combination -(c:ZMod q)*he

end Short

end
end
end Cubics
