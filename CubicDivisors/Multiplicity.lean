module

public import CubicDivisors.OuterScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The number of entries at a fixed row position or column modulus -/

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

/-- Root multiplicities up to a common height including `mb`. -/
def RootsUpTo (F : ℤ[X]) (Y E : ℝ) :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Y → ((res F n).card:ℝ) ≤ E

theorem same_modulus {r' : Line} (hc : Context F H P h) (hr : Left F H h u r)
    (hr' : Left F H h u r') (ht : r.t = r'.t) : r.m = r'.m := by
  have he := (hr.line hc).row.norm
  rw [ht,(hr'.line hc).row.norm] at he
  exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (hr.valid hc).hg he.symm)

theorem line_inj {r' : Line} (hc : Context F H P h) (hr : Left F H h u r)
    (hr' : Left F H h u r') (ht : r.t = r'.t) (hz : r.z = r'.z) : r = r' := by
  have hm := same_modulus hc hr hr' ht
  have hk : r.k = r'.k := by rw [hr.k,hr'.k,hm,ht,hz]
  cases r
  cases r'
  simp only [Line.mk.injEq]
  exact ⟨hm,hz,ht,hk⟩

theorem lines_bound (hc : Context F H P h) (ha : Constant F A)
    (hE : RootsUpTo F (scaleTop A H) E) (he : 1 ≤ E) (hu : u ∈ keys F H P h)
    (t : ℤ) :
    (((lines F H P h u).filter fun r => r.t = t).card:ℝ) ≤ E := by
  let S := (lines F H P h u).filter fun r => r.t = t
  rcases S.eq_empty_or_nonempty with h₁|⟨r,h₁⟩
  · change (S.card:ℝ) ≤ E
    rw [h₁,card_empty,Nat.cast_zero];linarith
  obtain ⟨hr,ht⟩ := mem_filter.mp h₁
  have hl := mem_lines hc hr
  have hh := hc.H_pos
  have hb : ((r.m*u.f.b:ℕ):ℝ) ≤ scaleTop A H := by
    rw [Nat.cast_mul]
    exact (mul_le_mul (Exchange.dyad_upper (by positivity) hl.dm) (fits hc ha hu).b
      (by positivity) (by positivity)).trans (scaleTop_product ha.large hc.high)
  apply le_trans _ (hE _ (Nat.mul_pos hl.m_pos hl.b_pos) hb)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Line.z
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hu := mem_lines hc hj
    rw [same_modulus hc hl hu (ht.trans hj'.symm)]
    exact hu.root
  · intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact line_inj hc (mem_lines hc hi) (mem_lines hc hj) (hi'.trans hj'.symm) hij

theorem columns_bound (hc : Context F H P h) (ha : Constant F A)
    (hE : RootsUpTo F (scaleTop A H) E) (he : 1 ≤ E) (u : Key)
    (p : ℕ) :
    (((columns F H P h u).filter fun s => s.p = p).card:ℝ) ≤ E := by
  let S := (columns F H P h u).filter fun s => s.p = p
  rcases S.eq_empty_or_nonempty with h₁|⟨s,h₁⟩
  · change (S.card:ℝ) ≤ E
    rw [h₁,card_empty,Nat.cast_zero];linarith
  obtain ⟨hs,hp⟩ := mem_filter.mp h₁
  have hr := mem_columns hc hs
  have hh := hc.H_pos
  have hm : (s.p:ℝ) ≤ scaleTop A H := by
    have hd := Nat.le_of_dvd (Exchange.dyad_pos hr.dd) (dvd_mul_left s.p u.f.b)
    exact (Nat.cast_le.mpr hd).trans
      ((Exchange.dyad_upper hc.pos.le hr.dd).trans
        ((by linarith [hc.le] : 2*P ≤ 2*H).trans (scaleTop_large ha.large hc.high)))
  apply le_trans _ (hE _ hr.p_pos hm)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Column.θ
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rw [hp,hj'.symm]
    exact (mem_columns hc hj).root
  · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hij
    exact congrArg₂ Column.mk ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij

end Expansion

end
end
end Cubics
