module

public import CubicDivisors.IdealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplicity summed by division by a prime ideal -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimeAverage

open PolynomialVisits PolynomialVisits.IdealSums NumberField Ideal Filter
open scoped Topology nonZeroDivisors Polynomial

variable {K : Type*} [Field K] [NumberField K]
variable {p q n m k : ℕ} {I J P : Ideal (𝓞 K)}
variable {x y c C D ε : ℝ} {F : ℤ[X]}

theorem ball_mul (hp : 0 < absNorm P) :
    P*I ∈ idealBall K n ↔ I ∈ idealBall K (n/absNorm P) := by
  rw [(idealBall_ball ..).mem,(idealBall_ball ..).mem,map_mul,Nat.le_div_iff_mul_le hp,
    mul_comm (absNorm I)]
  exact and_congr_left' ⟨fun h => Nat.pos_of_mul_pos_left h, Nat.mul_pos hp⟩

theorem orders_step (hp : Prime P) (hN : 1 < absNorm P) (n : ℕ) :
    orders P n = ((idealBall K (n/absNorm P)).card:ℝ) + orders P (n/absNorm P) := by
  have hn := lt_trans Nat.zero_lt_one hN
  let S := (idealBall K n).filter (fun I => P ∣ I)
  have he : orders P n = ∑ I ∈ S, (multiplicity P I:ℝ) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro I hi h
    have hu : ¬ P ∣ I := fun hd => h (mem_filter.mpr ⟨hi,hd⟩)
    rw [multiplicity_eq_zero_of_not_dvd hu,Nat.cast_zero]
  have hi : ∑ I ∈ idealBall K (n/absNorm P), (1+(multiplicity P I:ℝ)) =
      ∑ J ∈ S, (multiplicity P J:ℝ) := by
    refine sum_bij (fun I _ => P*I) ?_ ?_ ?_ ?_
    · exact fun I hI => mem_filter.mpr ⟨(ball_mul hn).mpr hI,dvd_mul_right ..⟩
    · exact fun I _ J _ hij => mul_left_cancel₀ hp.ne_zero hij
    · intro J hJ
      obtain ⟨hJ',I,rfl⟩ := mem_filter.mp hJ
      exact ⟨I,(ball_mul hn).mp hJ',rfl⟩
    · intro I hI
      rw [multiplicity_mul hp (ball_finite hp ((ball_mul hn).mpr hI)),
        hp.irreducible.multiplicity_self,Nat.cast_add,Nat.cast_one]
  rw [he,← hi,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one];rfl

theorem ideal_zero (K : Type*) [Field K] [NumberField K] : idealBall K 0 = ∅ := by
  ext I
  simp only [(idealBall_ball K _).mem,notMem_empty,iff_false]
  omega

theorem orders_bound (hp : Prime P) (hN : 1 < absNorm P)
    (hC : 0 < C) (hc : ∀ m, ((idealBall K m).card:ℝ) ≤ C*m) (n : ℕ) :
    orders P n ≤ 2*C*n/absNorm P := by
  have hn : (2:ℝ) ≤ absNorm P := by exact_mod_cast hN
  have hn' : 0 < (absNorm P:ℝ) := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hz|hz
    · simp [hz,orders,ideal_zero]
    rw [orders_step hp hN]
    have hi := ih _ (Nat.div_lt_self hz hN)
    have he : orders P (n/absNorm P) ≤ C*(↑(n/absNorm P):ℝ) := by
      refine hi.trans ((div_le_iff₀ hn').mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left hn
        (by positivity : 0 ≤ C*(↑(n/absNorm P):ℝ))]
    refine (add_le_add (hc _) he).trans ?_
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=absNorm P)) hC.le
    rw [mul_div_assoc]
    linarith only [ht]

end PrimeAverage

end
end
end Cubics
