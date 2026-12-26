module

public import CubicDivisors.Multiplicity
public import CubicDivisors.WeightedArea
public import CubicDivisors.OuterHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional group bound from the original cubic hypotheses -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

variable {A : ℝ}

theorem grid (hc : Context F H P h) (ha : Constant F A)
    (hE : RootsUpTo F (scaleTop A H) E) (he : 1 ≤ E) (hu : u ∈ keys F H P h) :
    Grid u.f u.t₀ H P E (lines F H P h u) (columns F H P h u) :=
  ⟨(fits hc ha hu).valid,fun _ hr => (mem_lines hc hr).line hc,
    fun _ hs => (mem_columns hc hs).onColumn hc.pos,
    lines_bound hc ha hE he hu,columns_bound hc ha hE he u⟩

def factorsFee (A E : ℝ) := periodicFee (A^3) E E + elementaryFee (A^3) E

theorem fee_nonneg (hA : 1 ≤ A) (he : 1 ≤ E) : 0 ≤ factorsFee A E := by
  have hh := Separation.gaussianRate_nonneg
  unfold factorsFee periodicFee elementaryFee
  positivity

theorem group_bound (hc : Context F H P h) (ha : Constant F A)
    (hE : RootsUpTo F (scaleTop A H) E) (he : 1 ≤ E) (hex : Estimate H E)
    (hα : rootWeight F (H^3) α) (hβ : rootWeight F P β) (hu : u ∈ keys F H P h) :
    ‖groupSum F H P h α β u‖ ≤ factorsFee A E * bill u.f H P := by
  have hg := grid hc ha hE he hu
  let _ : NeZero u.f.V := ⟨hg.valid.hV.ne'⟩
  let _ : NeZero u.f.star := ⟨hg.valid.hstar.ne'⟩
  rw [to_grid hc]
  obtain ⟨s,hs⟩ := (mem_keys hc hu).2
  exact hg.uniform hex ((fits hc ha hu).sizes ha hc.high) hc.high hc.medium hc.le
    (by linarith) (by linarith) (hs.b_le hc.pos) (row_weight hc hα u)
    (column_weight hc hβ hu) (fun _ hr => (mem_lines hc hr).slow hc ha)

def normPolynomial (f : Frame) :=
  normPoly f.B f.C f.D (f.l*f.u) (f.l*f.v)

theorem Left.norm_root (hr : Left F H h u r) (hc : Context F H P h) :
    u.t₀ ∈ res (normPolynomial u.f) (jump u.f) := by
  have hl := hr.line hc
  refine mem_res.mpr ⟨by rw [hr.t₀];exact (residue_mem _ (jump_pos _)).1,?_⟩
  rw [eval_equiv _ hl.tclass,normPolynomial,norm_eval]
  change (jump u.f:ℤ) ∣ u.f.norm r.t
  rw [hl.row.norm]
  exact dvd_mul_of_dvd_right (by exact_mod_cast hr.outside) _

end Expansion

end
end
end Cubics
