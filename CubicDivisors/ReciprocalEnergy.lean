module

public import CubicDivisors.SeparatedFibres
public import CubicDivisors.ReciprocalLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy of a finite sequence as a quadruple count and a second moment -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

def collisions (S : Finset ℕ) (u : ℕ → ZMod q) :=
  ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun z ↦ level u z.2 = level u z.1

def energy (S : Finset ℕ) (u : ℕ → ZMod q) : ℝ := (collisions S u).card

def progressionEnergy (q N : ℕ) (B j : ℤ) :=
  energy (kept q N B j) (inverseAt q B j)

theorem energy_pairs (S : Finset ℕ) (u : ℕ → ZMod q) :
    energy S u = ∑ p ∈ S ×ˢ S, ((pairs S u (level u p)).card:ℝ) := by
  unfold energy collisions
  rw [←sum_boole,sum_product]
  exact sum_congr rfl fun p _ ↦ sum_boole _ _

theorem level_sum [NeZero q] {M : Type*} [AddCommMonoid M]
    (S : Finset ℕ) (u : ℕ → ZMod q) (f : ZMod q → M) :
    (∑ p ∈ S ×ˢ S, f (level u p)) = ∑ l : ZMod q, (pairs S u l).card • f l := by
  rw [←sum_fiberwise (S ×ˢ S) (level u) (fun p ↦ f (level u p))]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [←sum_const]
  exact sum_congr rfl fun _ h ↦ congrArg f (mem_filter.mp h).2

theorem energy_levels [NeZero q] (S : Finset ℕ) (u : ℕ → ZMod q) :
    energy S u = ∑ l : ZMod q, ((pairs S u l).card:ℝ)^2 := by
  rw [energy_pairs,level_sum S u (fun l ↦ ((pairs S u l).card:ℝ))]
  simp only [nsmul_eq_mul,sq]

theorem energy_nonneg (S : Finset ℕ) (u : ℕ → ZMod q) : 0 ≤ energy S u :=
  Nat.cast_nonneg _

theorem progression_sum (q N : ℕ) (B j : ℤ) :
    progressionEnergy q N B j =
      ∑ p ∈ (kept q N B j) ×ˢ (kept q N B j),
        ((sliceAt q N B j (level (inverseAt q B j) p)).card:ℝ) :=
  energy_pairs _ _

theorem kept_square (q N : ℕ) (B j : ℤ) :
    (((kept q N B j) ×ˢ (kept q N B j)).card:ℝ) ≤ (N:ℝ)^2 := by
  rw [card_product,Nat.cast_mul,←sq]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast kept_count ..) _

theorem energy_split (E : Finset (ℕ × ℕ)) (ht : 0 ≤ t)
    (h : ∀ p ∈ (kept q N B j) ×ˢ (kept q N B j),
      ((sliceAt q N B j (level (inverseAt q B j) p)).card:ℝ) ≤ t + if p ∈ E then (N:ℝ) else 0) :
    progressionEnergy q N B j ≤ (N:ℝ)^2 * t + E.card * (N:ℝ) := by
  rw [progression_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←sum_filter (fun p ↦ p ∈ E) (fun _ ↦ (N:ℝ)),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right (kept_square ..) ht)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun _ h ↦ (mem_filter.mp h).2)) (by positivity)

end
end
end Cubics
