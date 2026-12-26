module

public import CubicDivisors.CombinedWeight
public import CubicDivisors.ProjectiveArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous cost of the smooth index divisor and real phase -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

variable {A : ℝ} {i : ℤ × ℤ} {J : ℕ}

def value (B C₁ D : ℤ) (i : ℤ × ℤ) := (idx B C₁ D i.1 i.2).natAbs

def part (B C₁ D : ℤ) (m : ℕ) (i : ℤ × ℤ) :=
  (factors (value B C₁ D i) m).1

def pricePair (B C₁ D : ℤ) (m : ℕ) (U : ℝ) (i : ℤ × ℤ) :=
  √((part B C₁ D m i:ℝ) * (U^3/value B C₁ D i))

structure PairRange (B C₁ D : ℤ) (U A Y : ℝ) (i : ℤ × ℤ) : Prop where
  prim : IsCoprime i.1 i.2
  hv : |(i.2:ℝ)| ≤ 2*U
  pos : 0 < value B C₁ D i
  val : (value B C₁ D i:ℝ) ≤ A*U^3
  cap : (value B C₁ D i:ℝ) ≤ Y

namespace PairRange

variable (h : PairRange B C₁ D U A Y i)
include h

theorem dvd (m : ℕ) : part B C₁ D m i ∣ value B C₁ D i := by
  exact (factors_spec h.pos m).product.symm ▸ dvd_mul_right _ _

theorem part_pos (m : ℕ) : 0 < part B C₁ D m i :=
  Nat.pos_of_dvd_of_pos (h.dvd m) h.pos

theorem part_small (m : ℕ) : part B C₁ D m i ≤ value B C₁ D i :=
  Nat.le_of_dvd h.pos (h.dvd m)

theorem part_mem (m : ℕ) : part B C₁ D m i ∈ smooth m Y :=
  (mem_smooth ((Nat.cast_nonneg _).trans h.cap)).mpr
    ⟨h.part_pos m,(Nat.cast_le.mpr (h.part_small m)).trans h.cap,
      (factors_spec h.pos m).onPart⟩

theorem dyad_mem : shell (value B C₁ D i) ∈ smooth 2 Y := shell_mem h.pos h.cap

theorem dyad_value (he : shell (value B C₁ D i) = J) :
    (J:ℝ) ≤ A*U^3 ∧ value B C₁ D i ≤ 2*J := by
  subst J
  exact ⟨(Nat.cast_le.mpr (shell_le h.pos)).trans h.val,le_shell _⟩

theorem within (hm : part B C₁ D m i = d) (he : shell (value B C₁ D i) = J) :
    Slice B C₁ D d ((2*(J:ℝ))^(1/3:ℝ)) i ∧ |(i.2:ℝ)| ≤ 2*U := by
  refine ⟨⟨h.prim,?_,?_⟩,h.hv⟩
  · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,← hm]
    exact h.dvd m
  rw [← rpow_mul_natCast (by positivity),← cast_magnitude]
  rw [show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num,rpow_one]
  exact Nat.cast_le.mpr (h.dyad_value he).2 |>.trans_eq (by push_cast; rfl)

theorem cost (hu : 1 ≤ 2*U) (hm : part B C₁ D m i = d)
    (he : shell (value B C₁ D i) = J) :
    pricePair B C₁ D m U i ≤ √((d:ℝ)*(U^3/J)) := by
  have hp : 0 < U := by linarith
  have hj : 0 < J := he ▸ shell_pos _
  have hx : J ≤ value B C₁ D i := he ▸ shell_le h.pos
  rw [pricePair,hm]
  gcongr

end PairRange

end Summation

end
end
end Cubics
