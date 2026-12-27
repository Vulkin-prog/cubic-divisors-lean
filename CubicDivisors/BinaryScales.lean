module

public import CubicDivisors.RectangleSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A disjoint cover of integers greater than one by powers of two -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

def index (n : ℕ) := Nat.log 2 (n-1)
def size (k : ℕ) := (2:ℝ)^k
def scales (Z r : ℝ) :=
  (range (Nat.log 2 ⌊Z⌋₊+1)).filter fun k => size k ≤ Z^r

theorem size_one (k : ℕ) : 1 ≤ size k := one_le_pow₀ (by norm_num)

theorem index_eq (hn : 1 < n) :
    index n = k ↔ n ∈ dyad (size k) := by
  rw [index,Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩),dyad,mem_Ioc,
    size,show (2:ℝ)*(2:ℝ)^k = (2:ℝ)^(k+1) by ring,
    show (2:ℝ)^k = ((2^k:ℕ):ℝ) by push_cast;rfl,
    show (2:ℝ)^(k+1) = ((2^(k+1):ℕ):ℝ) by push_cast;rfl,
    Nat.floor_natCast,Nat.floor_natCast]
  omega

theorem mem_scales (hz : 1 < Z) (hr : r ≤ 1) (hn : 1 < n) (hu : (n:ℝ) ≤ Z^r) :
    index n ∈ scales Z r := by
  have he : (n:ℝ) ≤ Z := hu.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz.le hr)
  have hc := (Nat.le_floor_iff' (by omega : n ≠ 0)).mpr he
  rw [scales,mem_filter,mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le n 1).trans hc)),
    (Exchange.dyad_lower ((index_eq hn).mp rfl)).le.trans hu⟩

theorem scales_bound (hz : 1 < Z) (r : ℝ) :
    ((scales Z r).card:ℝ) ≤ 1 + log Z / log 2 := by
  have hn := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hz.le).ne'
  have hu : (2:ℝ)^Nat.log 2 ⌊Z⌋₊ ≤ Z := by
    refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ Z))
    exact_mod_cast hn
  have he := log_le_log (by positivity) hu
  rw [log_pow] at he
  have ht := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr he
  unfold scales
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
  rw [card_range,Nat.cast_succ,add_comm]
  exact add_le_add le_rfl ht

theorem by_scales {α : Type*} (V : Finset α) (m : α → ℕ) (f : α → ℝ)
    (hz : 1 < Z) (hr : r ≤ 1) (hm : ∀ v ∈ V, 1 < m v ∧ (m v:ℝ) ≤ Z^r) :
    ∑ v ∈ V, f v = ∑ k ∈ scales Z r, ∑ v ∈ V with m v ∈ dyad (size k), f v := by
  rw [← sum_fiberwise_of_maps_to (g:=fun v => index (m v)) (t:=scales Z r)
    (fun v hv => mem_scales hz hr (hm v hv).1 (hm v hv).2)]
  refine sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl
  exact filter_congr fun v hv => index_eq (hm v hv).1

end Mass

end
end
end Cubics
