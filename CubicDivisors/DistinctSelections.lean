module

public import CubicDivisors.BandLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selections without replacement and their exact recursion -/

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

def ordered (U : Finset ι) (A : ι → Finset ℕ) :=
  (Fintype.piFinset (fun i => if i ∈ U then A i else {1})).filter fun v => Set.InjOn v U

omit [Fintype ι] [DecidableEq ι] in
def number (U : Finset ι) (v : ι → ℕ) := ∏ i ∈ U, v i
omit [Fintype ι] [DecidableEq ι] in
def weight (Z : ℝ) (U : Finset ι) (v : ι → ℕ) := ∏ i ∈ U, mass Z (v i)

theorem mem_ordered : v ∈ ordered U A ↔
    (∀ i ∈ U, v i ∈ A i) ∧ (∀ i ∉ U, v i = 1) ∧ Set.InjOn v U := by
  rw [ordered,mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i,hh⟩
  · rintro ⟨h,h',hh⟩
    exact ⟨fun i => by split <;> first | exact h i ‹_› | exact mem_singleton.mpr (h' i ‹_›),hh⟩

theorem ordered_empty (A : ι → Finset ℕ) : ordered ∅ A = {fun _ => 1} := by
  ext v
  rw [mem_ordered,mem_singleton,funext_iff]
  simp

theorem order_drop (hi : i ∉ U) (hv : v ∈ ordered (insert i U) A) :
    Function.update v i 1 ∈ ordered U A ∧ v i ∈ A i ∧ v i ∉ U.image (Function.update v i 1) := by
  obtain ⟨ha,hb,hc⟩ := mem_ordered.mp hv
  rw [coe_insert,Set.injOn_insert hi] at hc
  have he (j) (hj : j ∈ U) : Function.update v i 1 j = v j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  refine ⟨mem_ordered.mpr ⟨?_,?_,?_⟩,ha i (mem_insert_self ..),?_⟩
  · intro j hj;rw [he j hj];exact ha j (mem_insert_of_mem hj)
  · intro j hj
    by_cases h : j = i
    · simp [h]
    · rw [Function.update_of_ne h];exact hb j (by simp [h,hj])
  · intro a ha b hb heq
    rw [he a ha,he b hb] at heq
    exact hc.1 ha hb heq
  · intro h
    obtain ⟨j,hj,hv'⟩ := mem_image.mp h
    exact hc.2 ⟨j,hj,(he j hj).symm.trans hv'⟩

theorem order_add (hi : i ∉ U) (hv : v ∈ ordered U A) (hp : p ∈ A i)
    (hp' : p ∉ U.image v) : Function.update v i p ∈ ordered (insert i U) A := by
  obtain ⟨ha,hb,hc⟩ := mem_ordered.mp hv
  have he (j) (hj : j ∈ U) : Function.update v i p j = v j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  rw [mem_ordered,coe_insert,Set.injOn_insert hi]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · simpa using hp
    · rw [he j h];exact ha j h
  · intro j hj
    have hu := not_or.mp (mt mem_insert.mpr hj)
    rw [Function.update_of_ne hu.1];exact hb j hu.2
  · intro a ha b hb heq
    rw [he a ha,he b hb] at heq
    exact hc ha hb heq
  · rw [Function.update_self]
    rintro ⟨j,hj,h⟩
    exact hp' (mem_image.mpr ⟨j,hj,(he j hj).symm.trans h⟩)

theorem select_insert (hi : i ∉ U) (A : ι → Finset ℕ) {L : Type*} [AddCommMonoid L]
    (G : (ι → ℕ) → L) :
    ∑ v ∈ ordered (insert i U) A, G v =
      ∑ v ∈ ordered U A, ∑ p ∈ A i \ U.image v, G (Function.update v i p) := by
  rw [sum_sigma']
  refine sum_bij' (fun v _ => ⟨Function.update v i 1,v i⟩)
    (fun s _ => Function.update s.1 i s.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have hu := order_drop hi hv
    exact mem_sigma.mpr ⟨hu.1,mem_sdiff.mpr hu.2⟩
  · intro s hs
    have hu := mem_sigma.mp hs
    exact order_add hi hu.1 (mem_sdiff.mp hu.2).1 (mem_sdiff.mp hu.2).2
  · intro v _;simp
  · rintro ⟨v,p⟩ hs
    have hv : v i = 1 := (mem_ordered.mp (mem_sigma.mp hs).1).2.1 i hi
    simp only [Function.update_idem,Function.update_self]
    rw [show Function.update v i 1 = v by rw [← hv,Function.update_eq_self]]
  · intro v _;simp

omit [Fintype ι] in
theorem prod_update {L : Type*} [CommMonoid L] (hi : i ∉ U)
    (g : ℕ → L) (v : ι → ℕ) (p : ℕ) :
    ∏ j ∈ insert i U, g (Function.update v i p j) = (∏ j ∈ U, g (v j))*g p := by
  rw [prod_insert hi,Function.update_self,mul_comm]
  exact congrArg (· * g p) (prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)])

omit [Fintype ι] in
theorem number_update (hi : i ∉ U) (v : ι → ℕ) (p : ℕ) :
    number (insert i U) (Function.update v i p) = number U v * p :=
  prod_update hi id v p

omit [Fintype ι] in
theorem weight_update (hi : i ∉ U) (Z : ℝ) (v : ι → ℕ) (p : ℕ) :
    weight Z (insert i U) (Function.update v i p) = weight Z U v * mass Z p :=
  prod_update hi (mass Z) v p

end Mass

end
end
end Cubics
