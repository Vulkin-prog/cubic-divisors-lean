module

public import CubicDivisors.CubicGrowth
public import CubicDivisors.BoxErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One finite range of powers for each prime across the interval -/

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

def levels (Z : ℝ) (p : ℕ) := ⌊3 / mass Z p⌋₊

theorem levels_cost (hz : 1 < Z) (hp : Nat.Prime p) :
    (levels Z p:ℝ) * mass Z p ≤ 3 := by
  have hp' := mass_pos hz hp
  exact (le_div_iff₀ hp').mp (Nat.floor_le (by positivity))

theorem levels_bound (hz : 1 < Z) (hp : Nat.Prime p) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    m.factorization p ≤ levels Z p := by
  have hp' := mass_pos hz hp
  have he := Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    ((hp.pow_dvd_iff_le_factorization hm).mpr le_rfl)
  have he' : (p:ℝ)^(m.factorization p) ≤ (m:ℝ) := by exact_mod_cast he
  have hh := hp.pos
  have hl := log_le_log (by positivity) (he'.trans hu)
  rw [log_pow,log_pow] at hl
  push_cast at hl
  rw [levels,Nat.le_floor_iff (by positivity),le_div_iff₀ hp',mass,← mul_div_assoc,
    div_le_iff₀ (log_pos hz)]
  exact hl

theorem sum_powers (hz : 1 < Z) (hp : Nat.Prime p) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    (m.factorization p:ℝ) =
      ∑ j ∈ range (levels Z p + 1), if p^(j+1) ∣ m then (1:ℝ) else 0 := by
  rw [sum_boole]
  have h : ((range (levels Z p + 1)).filter fun j => p^(j+1) ∣ m) =
      range (m.factorization p) := by
    ext j
    rw [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization hm,mem_range]
    have := levels_bound hz hp hm hu
    omega
  rw [h,card_range]

theorem sum_portions (hx : 1 < X) (hc : 2 ≤ C) (h : Scaled F X C) (hp : Nat.Prime p) :
    ∑ n ∈ dyad X, portion (C*X) (value F n) p =
      (∑ j ∈ range (levels (C*X) p + 1), ((hits F X (p^(j+1))).card:ℝ)) * mass (C*X) p := by
  have hz := hx.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ X) (by linarith : 1 ≤ C))
  unfold portion
  rw [← sum_mul]
  congr 1
  calc
    _ = ∑ n ∈ dyad X, ∑ j ∈ range (levels (C*X) p + 1),
        if p^(j+1) ∣ value F n then (1:ℝ) else 0 :=
      sum_congr rfl fun n hn => sum_powers hz hp (h n hn).1 (h n hn).2.1
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_boole]
      congr 2
      ext n
      simp only [mem_filter,hits,Int.natCast_dvd,value]
      exact mem_filter

end Mass

end
end
end Cubics
