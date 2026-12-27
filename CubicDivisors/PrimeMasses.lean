module

public import CubicDivisors.PrimeDistribution
public import CubicDivisors.OriginalCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized logarithmic masses and residue densities -/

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

def primes (Z : ℝ) := ⌊Z⌋₊.primesLE
def mass (Z : ℝ) (p : ℕ) := log p / log Z
def band (Z a b : ℝ) := (primes Z).filter fun p => a < mass Z p ∧ mass Z p ≤ b
def density (F : ℤ[X]) (n : ℕ) := (rho F n:ℝ) / n
def atom (F : ℤ[X]) (Z : ℝ) (p : ℕ) := mass Z p * density F p

theorem mem_primes : p ∈ primes Z ↔ Nat.Prime p ∧ (p:ℝ) ≤ Z := by
  rw [primes,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2,(Nat.le_floor_iff' h.2.ne_zero).mp h.1⟩,
    fun h => ⟨(Nat.le_floor_iff' h.1.ne_zero).mpr h.2,h.1⟩⟩

theorem mem_band : p ∈ band Z a b ↔ p ∈ primes Z ∧ a < mass Z p ∧ mass Z p ≤ b :=
  mem_filter

theorem mass_pos (hz : 1 < Z) (hp : Nat.Prime p) : 0 < mass Z p :=
  div_pos (log_pos (by exact_mod_cast hp.one_lt)) (log_pos hz)

theorem mass_le_one (hz : 1 < Z) (hp : p ∈ primes Z) : mass Z p ≤ 1 := by
  obtain ⟨hp',hl⟩ := mem_primes.mp hp
  exact div_le_one_of_le₀ (log_le_log (Nat.cast_pos.mpr hp'.pos) hl) (log_pos hz).le

theorem mass_le (hz : 1 < Z) (hp : Nat.Prime p) :
    mass Z p ≤ t ↔ (p:ℝ) ≤ Z^t := by
  rw [mass,div_le_iff₀ (log_pos hz),le_rpow_iff_log_le (Nat.cast_pos.mpr hp.pos) (by linarith)]

theorem density_nonneg (F : ℤ[X]) (p : ℕ) : 0 ≤ density F p := by
  unfold density;positivity

theorem atom_nonneg (F : ℤ[X]) (hz : 1 < Z) (hp : Nat.Prime p) : 0 ≤ atom F Z p :=
  mul_nonneg (mass_pos hz hp).le (density_nonneg F p)

theorem local_max (hf : Cubic F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p k : ℕ, Nat.Prime p → 0 < k → (rho F (p^k):ℝ) ≤ B := by
  obtain ⟨C,hC⟩ := hf.local_bound.powers
  refine ⟨C+1,le_add_of_nonneg_left (Nat.cast_nonneg _),?_⟩
  intro p k hp hk
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← res_count]
  exact (Nat.cast_le.mpr (hC hp hk)).trans (le_add_of_nonneg_right zero_le_one)

theorem atom_bound (hz : 1 < Z) (hp : Nat.Prime p)
    (hc : (rho F p:ℝ) ≤ B) : atom F Z p ≤ B/log Z := by
  have hh : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ht := log_pos hz
  have hn := log_natCast_nonneg p
  have hw : log p / p ≤ 1 :=
    div_le_one_of_le₀ (by linarith [log_le_sub_one_of_pos hh]) hh.le
  unfold atom mass density
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right ht,mul_div_left_comm]
  exact (mul_le_of_le_one_right (by positivity) hw).trans hc

end Mass

end
end
end Cubics
