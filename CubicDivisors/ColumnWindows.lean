module

public import CubicDivisors.BoxLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A row price permitting singletons and an arbitrary range of primes -/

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

def columnWeight (Z : ℝ) (S : Finset ℕ) (d : ℕ) (_ : ℕ) : ℂ :=
  if d ∈ S then (mass Z d:ℂ) else 0

def rowPrice (F : ℤ[X]) (X P : ℝ) (β : ℕ → ℕ → ℂ) (m : ℕ) :=
  ∑ x ∈ res F m, ⨆ p : Options (fun I _ => Near X I), ‖delta F P β m x p.val.1 p.val.2‖

theorem col_weight (F : ℤ[X]) (P : ℝ) (hz : 1 < Z) (hs : S ⊆ primes Z) :
    rootWeight F P (columnWeight Z S) := by
  intro d _ _ _
  rw [columnWeight]
  split_ifs with h
  · have hp := hs h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos hz (mem_primes.mp hp).1)]
    exact mass_le_one hz hp
  · simp

theorem row_upper (hx : 0 ≤ X) (hm : 0 < m) (hβ : rootWeight F P β) (J : Span) :
    (∑ x ∈ res F m, ‖delta F P β m x (block X) J‖) ≤ rowPrice F X P β m := by
  refine sum_le_sum fun x _ => ?_
  let p : Options (fun I _ => Near X I) := ⟨(block X,J),block_near hx⟩
  refine le_ciSup (f:=fun a : Options (fun I _ => Near X I) =>
    ‖delta F P β m x a.val.1 a.val.2‖) ?_ p
  refine ⟨∑ d ∈ dyad P, ((res F (m*d)).card:ℝ),?_⟩
  rintro _ ⟨a,rfl⟩
  exact delta_bound hm hβ x _ _

theorem price_nonneg (hx : 0 ≤ X) (hm : 0 < m) (hβ : rootWeight F P β) :
    0 ≤ rowPrice F X P β m :=
  le_trans (sum_nonneg fun _ _ => norm_nonneg _) (row_upper hx hm hβ (block X))

theorem delta_total (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) (Z P : ℝ)
    (S : Finset ℕ) (J : Span) :
    ∑ x ∈ res F m, delta F P (columnWeight Z S) m x (block X) J =
      Complex.ofReal (∑ d ∈ (dyad P ∩ S).filter (fun d : ℕ => J.contains d),
        mass Z d * error F X (m*d)) := by
  unfold delta
  rw [sum_comm,Complex.ofReal_sum]
  let D := (dyad P).filter (fun d : ℕ => J.contains d)
  let E := (dyad P ∩ S).filter (fun d : ℕ => J.contains d)
  symm
  have he : E ⊆ D := fun d hd => mem_filter.mpr
    ⟨(mem_inter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  refine sum_subset_zero_on_sdiff he ?_ ?_
  · intro d hd
    have hu := mem_sdiff.mp hd
    have hn : d ∉ S := fun hs => hu.2 (mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_filter.mp hu.1).1,hs⟩,(mem_filter.mp hu.1).2⟩)
    simp [columnWeight,hn]
  · intro d hd
    obtain ⟨hd',hs⟩ := mem_inter.mp (mem_filter.mp hd).1
    rw [sum_fiberwise_of_maps_to (s:=res F (m*d)) (t:=res F m) (g:=fun z => z%m)
      (fun z hz => reduce hz (dvd_mul_right ..)),error_sum F hx (Nat.mul_pos hm
        (Exchange.dyad_pos hd')),mul_sum,Complex.ofReal_sum]
    exact sum_congr rfl fun z _ => by rw [Complex.ofReal_mul,columnWeight,ite_eq_left hs]

end Mass

end
end
end Cubics
