module

public import CubicDivisors.PrimeMasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distribution of the mass in half-open intervals -/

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

theorem cut (hz : 1 < Z) (ht : t ≤ 1) :
    (primes Z).filter (fun p => mass Z p ≤ t) = ⌊Z^t⌋₊.primesLE := by
  ext p
  rw [mem_filter,mem_primes,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp,_⟩,he⟩
    exact ⟨(Nat.le_floor_iff' hp.ne_zero).mpr ((mass_le hz hp).mp he),hp⟩
  · rintro ⟨he,hp⟩
    have hu := (Nat.le_floor_iff' hp.ne_zero).mp he
    have hw : Z^t ≤ Z := by simpa using Real.rpow_le_rpow_of_exponent_le hz.le ht
    exact ⟨⟨hp,hu.trans hw⟩,(mass_le hz hp).mpr hu⟩

theorem atoms_cdf (F : ℤ[X]) (hz : 1 < Z) (ht : t ≤ 1) :
    ∑ p ∈ primes Z with mass Z p ≤ t, atom F Z p = sumLog (rho F) ⌊Z^t⌋₊ / log Z := by
  rw [cut hz ht,sumLog,sum_div]
  exact sum_congr rfl fun p _ => by unfold atom density mass;ring

theorem band_eq (F : ℤ[X]) (hz : 1 < Z) (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ p ∈ band Z a b, atom F Z p =
      sumLog (rho F) ⌊Z^b⌋₊/log Z - sumLog (rho F) ⌊Z^a⌋₊/log Z := by
  rw [← atoms_cdf F hz hb,← atoms_cdf F hz (hab.trans hb),band,sum_filter,
    sum_filter,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by split_ifs <;> grind

theorem band_limit (hf : Cubic F) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun Z : ℝ => ∑ p ∈ band Z a b, atom F Z p) atTop (𝓝 (b-a)) := by
  have he := irreducible_log hf.irred
  refine ((he.cumulative (ha.trans hab) hb).sub
    (he.cumulative ha (hab.trans hb))).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Z hz
  exact (band_eq F hz hab hb).symm

theorem full_band (hz : 1 < Z) : band Z 0 1 = primes Z :=
  filter_true_of_mem fun _ hp => ⟨mass_pos hz (mem_primes.mp hp).1,mass_le_one hz hp⟩

theorem full_limit (hf : Cubic F) :
    Tendsto (fun Z : ℝ => ∑ p ∈ primes Z, atom F Z p) atTop (𝓝 1) := by
  have ht := band_limit hf (a:=0) le_rfl zero_le_one le_rfl
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Z hz
  rw [full_band hz]

end Mass

end
end
end Cubics
