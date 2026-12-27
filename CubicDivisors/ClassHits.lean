module

public import CubicDivisors.MaximalIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating complete roots in the count of divisible values -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.Interval Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {z : ℕ}

def block (X : ℝ) : Span := ⟨X,max X (2*X),le_max_left ..⟩

theorem block_hi (hx : 0 ≤ X) : (block X).hi = 2*X :=
  max_eq_right (by linarith)

theorem block_near (hx : 0 ≤ X) : Near X (block X) := by
  rw [Near,block_hi hx]
  change |X| ≤ 2*X ∧ _
  rw [abs_of_nonneg hx,abs_of_nonneg (by positivity : 0 ≤ 2*X)]
  exact ⟨by linarith,le_rfl⟩

theorem block_length (hx : 0 ≤ X) : (block X).length = X := by
  rw [Span.length,block_hi hx]
  change 2*X-X = X;ring

theorem block_mem (hx : 0 ≤ X) : (n:ℤ) ∈ (block X).integers ↔ n ∈ dyad X := by
  rw [Span.mem_integers,Int.cast_natCast,Span.contains,block_hi hx,dyad,mem_Ioc,
    Nat.floor_lt hx,Nat.le_floor_iff (by positivity)]
  rfl

theorem block_count (hx : 0 ≤ X) (hz : z < m) :
    (block X).count m z = ((dyad X).filter fun n : ℕ => n%m=z).card := by
  symm
  unfold Span.count
  refine card_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn',hm⟩ := mem_filter.mp hn
    rw [mem_filter,block_mem hx,Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_eq_of_lt hz]
    exact ⟨hn',hm.symm⟩
  · exact fun _ _ _ _ h => Int.ofNat_injective h
  · intro k hk
    obtain ⟨hi,he⟩ := mem_filter.mp hk
    have hu := (Span.mem_integers.mp hi).1
    change X < (k:ℝ) at hu
    have hk' : (0:ℤ) ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
    refine ⟨k.toNat,?_,Int.toNat_of_nonneg hk'⟩
    rw [mem_filter,← block_mem hx,Int.toNat_of_nonneg hk']
    rw [← Int.toNat_of_nonneg hk',Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_eq_of_lt hz] at he
    exact ⟨hi,he.symm⟩

def hits (F : ℤ[X]) (X : ℝ) (m : ℕ) :=
  (dyad X).filter fun n : ℕ => (m:ℤ) ∣ F.eval n

theorem hit_iff (F : ℤ[X]) (hm : 0 < m) :
    n ∈ hits F X m ↔ n ∈ dyad X ∧ n%m ∈ res F m := by
  rw [hits,mem_filter,mem_res,and_iff_right (Nat.mod_lt n hm),
    eval_equiv F (Int.natCast_modEq_iff.mpr (Nat.mod_modEq n m))]

theorem hits_count (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) :
    (hits F X m).card = ∑ z ∈ res F m, (block X).count m z := by
  rw [card_eq_sum_card_fiberwise (s:=hits F X m) (t:=res F m) (f:=fun n => n%m)
    (fun _ hn => ((hit_iff F hm).mp hn).2)]
  refine sum_congr rfl fun z hz => ?_
  rw [block_count hx (mem_res.mp hz).1]
  congr 1
  ext n
  simp only [mem_filter,hit_iff F hm]
  grind

end Mass

end
end
end Cubics
