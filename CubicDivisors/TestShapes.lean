module

public import CubicDivisors.TestBoundaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Riemann and support conditions for each of the three tests -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Charge

open Cubics.Mass
open Filter MeasureTheory
open scoped Topology
variable {Z Y T R x y a b r s u t c X C : ℝ} {P Q : Finset ℕ}
variable {p q m k : ℕ} {v : Fin k → ℕ} {G : (Fin k → ℝ) → ℝ}

open Cubics.Mesh Cubics.Summation
open scoped Polynomial
variable {F : ℤ[X]} {z : Fin k → ℝ} {w : Fin (k+1) → ℝ}

theorem solo_valid : Test solo := by
  have hc : Continuous (fun z : Fin 1 → ℝ => alpha (z 0)) := by unfold alpha;fun_prop
  constructor
  · intro z;unfold solo;split
    next hr =>
      refine ⟨(alpha_pos hr).le,?_⟩
      unfold alpha;rw [div_le_iff₀ (by norm_num)];norm_num;linarith [hr.1]
    next => norm_num
  · intro z hz
    have hh : strand (z 0) := by by_contra ht;exact hz (ite_eq_right ht)
    rw [span_one]
    refine ⟨hh,fun i => ?_,fun i => ?_⟩ <;> rw [Subsingleton.elim i (0:Fin 1)]
    · change 0 ≤ z 0;linarith [hh.1]
    · change z 0 ≤ 1;linarith [hh.2]
  · intro z hz
    exact open_ite (f:=fun a => strand (a 0))
      (isOpen_Ioo.preimage (continuous_apply 0)) hc
      (by by_contra ht;exact hz (ite_eq_right ht))
  · exact stable_ite (f:=fun a => strand (a 0))
      (stable_between (continuous_apply 0) (coordinate_diff _) _ _) hc

theorem pair_valid {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g)
    (hu : ∀ z, a < z 0 → z 0 < b → c < z 1 → z 1 < d → strand (z 0+z 1) →
      0 ≤ g z ∧ g z ≤ 10) :
    Test (fun z => if a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d ∧ strand (z 0+z 1)
      then g z else 0) := by
  let f (z : Fin 2 → ℝ) := a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d ∧ strand (z 0+z 1)
  have he : IsOpen {z | f z} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
        (isOpen_Ioo.preimage ((continuous_apply 0).add (continuous_apply 1))))))
  have hs : Stable f := by
    filter_upwards [stable_between (continuous_apply (0:Fin 2)) (coordinate_diff 0) a b,
      stable_between (continuous_apply (1:Fin 2)) (coordinate_diff 1) c d,
      stable_between ((continuous_apply 0).add (continuous_apply 1)) pair_diff (3/4) (4/5)]
      with z h₁ h₂ h₃
    filter_upwards [h₁,h₂,h₃] with y hy hy' hy''
    unfold f strand
    tauto
  constructor
  · intro z;split
    next hz => exact hu z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
    next => norm_num
  · intro z hz
    have hh : f z := by by_contra ht;exact hz (ite_eq_right ht)
    obtain ⟨h₁,h₂,h₃,h₄,hr⟩ := hh
    rw [span_two]
    refine ⟨hr,fun i => ?_,fun i => ?_⟩
    · change 0 ≤ z i
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl <;> linarith
    · change z i ≤ 1
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl <;> linarith
  · exact fun _ hz => open_ite he hg (by by_contra ht;exact hz (ite_eq_right ht))
  · exact stable_ite hs hg

theorem split_valid : Test splitPair := by
  convert! pair_valid (a:=1/4) (b:=edge) (c:=edge) (d:=11/20) (by norm_num)
    (by unfold edge;norm_num) (by unfold edge;norm_num) (by norm_num)
    (g:=fun z => beta (z 0+z 1)) (by unfold beta;fun_prop) ?_ using 1
  · ext z; simp [splitPair,splitRange]
  intro z _ _ _ _ hr
  refine ⟨(beta_pos hr).le,?_⟩
  unfold beta;rw [div_le_iff₀ (by norm_num)];norm_num;linarith [hr.1]

theorem mixed_valid : Test mixedPair := by
  convert! pair_valid (a:=11/20) (b:=3/4) (c:=0) (d:=1/4) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (g:=fun z => gamma (z 0)) (by unfold gamma;fun_prop) ?_ using 1
  · ext z; simp [mixedPair,mixedRange]
  intro z hl hu _ _ _
  refine ⟨(gamma_pos hu).le,?_⟩
  unfold gamma;rw [div_le_iff₀ (by norm_num)];norm_num;linarith

end Charge

end
end
end Cubics
