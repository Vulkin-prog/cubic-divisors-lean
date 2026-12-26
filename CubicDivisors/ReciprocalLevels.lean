module

public import CubicDivisors.StepPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fibres of the sum of two reciprocals in a finite progression -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)

def linear (q : ℕ) (B j : ℤ) (x : ℕ) : ZMod q := B + j*x

def kept (q N : ℕ) (B j : ℤ) := (Icc 1 N).filter fun x ↦ IsUnit (linear q B j x)

def inverseAt (q : ℕ) (B j : ℤ) (x : ℕ) := (linear q B j x)⁻¹

def level (u : ℕ → ZMod q) (p : ℕ × ℕ) := u p.1 + u p.2

def pairs (S : Finset ℕ) (u : ℕ → ZMod q) (l : ZMod q) :=
  (S ×ˢ S).filter fun p ↦ level u p = l

def sliceAt (q N : ℕ) (B j : ℤ) (l : ZMod q) :=
  pairs (kept q N B j) (inverseAt q B j) l

theorem kept_mem : x ∈ kept q N B j ↔ (1 ≤ x ∧ x ≤ N) ∧ IsUnit (linear q B j x) := by
  rw [kept,mem_filter,mem_Icc]

theorem kept_count (q N : ℕ) (B j : ℤ) : (kept q N B j).card ≤ N := by
  exact (card_filter_le ..).trans_eq (by rw [Nat.card_Icc]; omega)

theorem slice_mem : p ∈ sliceAt q N B j l ↔
    (p.1 ∈ kept q N B j ∧ p.2 ∈ kept q N B j) ∧ level (inverseAt q B j) p = l := by
  rw [sliceAt,pairs,mem_filter,mem_product]

theorem inv_relation (h : p ∈ sliceAt q N B j l) :
    l * linear q B j p.1 * linear q B j p.2 = linear q B j p.1 + linear q B j p.2 := by
  obtain ⟨⟨hx,hy⟩,rfl⟩ := slice_mem.mp h
  have he := ZMod.inv_mul_of_unit _ (kept_mem.mp hx).2
  have hf := ZMod.inv_mul_of_unit _ (kept_mem.mp hy).2
  unfold level inverseAt
  linear_combination linear q B j p.2 * he + linear q B j p.1 * hf

include hq in
theorem period_injective (hu : N ≤ period q j) (hx : x ∈ kept q N B j)
    (hy : y ∈ kept q N B j) (h : inverseAt q B j x = inverseAt q B j y) : x = y := by
  obtain ⟨⟨hx₀,hx₁⟩,hx'⟩ := kept_mem.mp hx
  obtain ⟨⟨hy₀,hy₁⟩,hy'⟩ := kept_mem.mp hy
  have hh : linear q B j x = linear q B j y := by
    have hu := ZMod.inv_mul_of_unit _ hx'
    have hv := ZMod.inv_mul_of_unit _ hy'
    rw [inverseAt,inverseAt] at h
    rw [←h] at hv
    linear_combination linear q B j y * hu - linear q B j x * hv
  have hn : (j:ZMod q) * (((x:ℤ)-y:ℤ):ZMod q) = 0 := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    unfold linear at hh
    linear_combination hh
  have hd := (period_cancel hq _ _).mp hn
  by_contra he
  have hle := Nat.le_of_dvd (show 0 < ((x:ℤ)-y).natAbs by omega)
    (show period q j ∣ ((x:ℤ)-y).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  omega

include hq in
theorem slice_count (hu : N ≤ period q j) (B : ℤ) (l : ZMod q) :
    (sliceAt q N B j l).card ≤ N := by
  refine le_trans (card_le_card_of_injOn Prod.fst (t := kept q N B j)
    (fun p h ↦ (slice_mem.mp h).1.1) ?_) (kept_count ..)
  intro p h p' h' e
  obtain ⟨⟨_,hy⟩,hh⟩ := slice_mem.mp h
  obtain ⟨⟨_,hy'⟩,hh'⟩ := slice_mem.mp h'
  refine Prod.ext e (period_injective hq hu hy hy' ?_)
  rw [level,e,←hh',level] at hh
  exact add_left_cancel hh

end
end
end Cubics
