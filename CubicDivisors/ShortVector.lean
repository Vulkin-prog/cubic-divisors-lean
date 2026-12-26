module

public import CubicDivisors.Seed
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A short integral congruence for every residue -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

abbrev Box (N : ℕ) := Fin (N+1) × Fin (N+1) × Fin (N+1)

def diff {N : ℕ} (a b : Fin (N+1)) : ℤ := a.val - (b.val:ℤ)

theorem diff_size {N : ℕ} (a b : Fin (N+1)) : (diff a b).natAbs ≤ N := by
  unfold diff
  omega

theorem diff_eq {N : ℕ} {a b : Fin (N+1)} (h : diff a b = 0) : a = b := by
  unfold diff at h
  omega

def projection (M : ℕ) (x : ℤ) {N : ℕ} (v : Box N) : ZMod M :=
  ((v.1.val:ℤ) - point (v.2.1.val:ℤ) (v.2.2.val:ℤ) x : ℤ)

theorem vector {N : ℕ} (hn : N < M) (hc : M < (N+1)^3) (x : ℤ) :
    ∃ t u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ t.natAbs ≤ N ∧ u.natAbs ≤ N ∧ v.natAbs ≤ N ∧
      (M:ℤ) ∣ t - point u v x := by
  have : NeZero M := ⟨(lt_of_le_of_lt (Nat.zero_le _) hn).ne'⟩
  have hcard : Fintype.card (ZMod M) < Fintype.card (Box N) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_prod,Fintype.card_fin]
    convert hc using 1
    ring
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (projection M x (N := N)) hcard
  let t := diff a.1 b.1
  let u := diff a.2.1 b.2.1
  let v := diff a.2.2 b.2.2
  have hdiv : (M:ℤ) ∣ t - point u v x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := sub_eq_zero.mpr he
    unfold projection point at h
    unfold t u v diff point
    push_cast at h ⊢
    linear_combination h
  refine ⟨t,u,v,?_,diff_size ..,diff_size ..,diff_size ..,hdiv⟩
  by_contra! h
  have ht : (M:ℤ) ∣ t := by simpa [h.1,h.2,point] using hdiv
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (diff_size ..) hn)
  exact hab (Prod.ext (diff_eq hz) (Prod.ext (diff_eq h.1) (diff_eq h.2)))

structure Short (M : ℕ) (x : ℤ) (H : ℝ) (t u v : ℤ) : Prop where
  nz : u ≠ 0 ∨ v ≠ 0
  ht : |(t:ℝ)| ≤ 2*H
  hu : |(u:ℝ)| ≤ 2*H
  hv : |(v:ℝ)| ≤ 2*H
  congr : (M:ℤ) ∣ t - point u v x

theorem short (hH : 2 ≤ H) (hM : H^3 < M) (hm : (M:ℝ) ≤ 2*H^3) (x : ℤ) :
    ∃ t u v : ℤ, Short M x H t u v := by
  have h : 0 < H := by linarith
  have hpow : 2*H ≤ H^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ H^2 by nlinarith) h.le]
  let N := ⌊2*H⌋₊
  have hn : (N:ℝ) ≤ 2*H := Nat.floor_le (by positivity)
  have hc : 2*H < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hn' : N < M := by exact_mod_cast (hn.trans hpow).trans_lt hM
  have hm' : M < (N+1)^3 := by
    have hu : (M:ℝ) < ((N:ℝ)+1)^3 := by
      exact lt_of_le_of_lt (hm.trans (by nlinarith [pow_nonneg h.le 3]))
        (pow_lt_pow_left₀ hc (by positivity) (by decide : (3:ℕ) ≠ 0))
    exact_mod_cast hu
  obtain ⟨t,u,v,hnz,ht,hu,hv,hd⟩ := vector hn' hm' x
  have lift (z : ℤ) (hz : z.natAbs ≤ N) : |(z:ℝ)| ≤ 2*H := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (Nat.cast_le.mpr hz).trans hn
  exact ⟨t,u,v,hnz,lift _ ht,lift _ hu,lift _ hv,hd⟩

end Lattice

end
end
end Cubics
