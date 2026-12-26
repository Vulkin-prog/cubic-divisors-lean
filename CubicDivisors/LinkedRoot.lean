module

public import CubicDivisors.Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preserving both root coefficients under the product reindexing -/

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

theorem Left.line (hr : Left F H h u r) (hc : Context F H P h) : OnLine u.f u.t₀ H r := by
  obtain ⟨v,hv,ht⟩ := hr.spec hc
  refine ⟨?_,?_,by rw [ht];exact v.short.ht,Exchange.dyad_lower hr.dm⟩
  · rw [hr.k,hv,ht]
    exact v.row hr.m_pos (v.valid hc.cubic.anisotropic hr.m_pos hc.cubic.leading
      hc.nonzero hr.b_pos) (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _))
  · rw [hr.t₀]
    exact (residue_mem r.t (jump_pos _)).2

theorem Left.theta (hr : Left F H h u r) : u.θb ∈ res F u.f.b := by
  rw [hr.θ]
  exact reduce hr.root (dvd_mul_left ..)

def colRoot (u : Key) (s : Column) :=
  if he : u.f.b.Coprime s.p then (Nat.chineseRemainder he u.θb s.θ).val else 0

theorem Right.crt (hs : Right F P u s) (hb : 0 < u.f.b) :
    colRoot u s < u.f.b*s.p ∧ colRoot u s ≡ u.θb [MOD u.f.b] ∧
      colRoot u s ≡ s.θ [MOD s.p] := by
  have he := (Nat.coprime_mul_iff_right.mp hs.cop).2.symm
  rw [colRoot,dite_eq_left he]
  exact ⟨Nat.chineseRemainder_lt_mul he _ _ hb.ne' hs.p_pos.ne',
    (Nat.chineseRemainder he _ _).prop⟩

theorem Right.root_b (hs : Right F P u s) (ht : u.θb ∈ res F u.f.b) :
    colRoot u s ∈ res F (u.f.b*s.p) := by
  have he := (Nat.coprime_mul_iff_right.mp hs.cop).2.symm
  obtain ⟨z,hz,h₁,h₂⟩ := combine he ht hs.root
  obtain ⟨hl,hu,hv⟩ := hs.crt (lt_of_le_of_lt (Nat.zero_le _) (mem_res.mp ht).1)
  have hc : colRoot u s = z := by
    refine ((Nat.modEq_and_modEq_iff_modEq_mul he).mp ⟨?_,?_⟩).eq_of_lt_of_lt hl
      (mem_res.mp hz).1
    · exact hu.trans (h₁ ▸ (Nat.mod_modEq z u.f.b))
    · exact hv.trans (h₂ ▸ (Nat.mod_modEq z s.p))
  exact hc.symm ▸ hz

theorem Link.lower_right (hi : Link i u r s) (hr : Left F H h u r)
    (hs : Right F P u s) : i.z%i.d = colRoot u s := by
  have he := (Nat.coprime_mul_iff_right.mp hs.cop).2.symm
  obtain ⟨hl,hu,hv⟩ := hs.crt hr.b_pos
  rw [hi.d]
  refine ((Nat.mod_modEq _ _).trans ((Nat.modEq_and_modEq_iff_modEq_mul he).mp
    ⟨?_,?_⟩)).eq_of_lt_of_lt (Nat.mod_lt _ (Nat.mul_pos hr.b_pos hs.p_pos)) hl
  · rw [hr.θ,← hi.first,Nat.mod_mod_of_dvd _ (dvd_mul_left ..)] at hu
    exact (Nat.mod_modEq _ _).symm.trans hu.symm
  · rw [← hi.second] at hv
    exact (Nat.mod_modEq _ _).symm.trans hv.symm

def rowCoefficient (α : ℕ → ℕ → ℂ) (r : Line) := α r.m (r.z%r.m)

def columnCoefficient (u : Key) (β : ℕ → ℕ → ℂ) (s : Column) :=
  β (u.f.b*s.p) (colRoot u s)

end Expansion

end
end
end Cubics
