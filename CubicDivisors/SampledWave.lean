module

public import CubicDivisors.TestOrder
public import CubicDivisors.GaussianPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing the bilinear phase under bounds only on the sampled coordinates -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open scoped ComplexConjugate

variable {ι X Y : Type*} {S : Finset ι} {x : ι → X} {y : ι → Y}
variable {u v : ι → ℂ} {B C : ℝ} {k q : ℕ}

theorem Test.on_samples (ht : Test S x y u B) (a : X → ℂ) (b : Y → ℂ)
    (ha : ∀ i ∈ S, ‖a (x i)‖ ≤ 1) (hb : ∀ i ∈ S, ‖b (y i)‖ ≤ 1) :
    Test S x y (fun i => u i * (a (x i) * b (y i))) B := by
  let a' (z : X) := if ‖a z‖ ≤ 1 then a z else 0
  let b' (z : Y) := if ‖b z‖ ≤ 1 then b z else 0
  apply (ht.weigh a' b' (by intro i;unfold a';split <;> simp_all)
    (by intro i;unfold b';split <;> simp_all)).congr
  intro i hi
  simp only [a',b',ite_eq_left (ha i hi),ite_eq_left (hb i hi)]

theorem Test.wave_sum (ht : Test S x y u B) (hB : 0 ≤ B)
    (a : X → ℝ) (b : Y → ℝ) {R : ℝ} (hr : 1 ≤ R)
    (ha : ∀ i ∈ S, |a (x i)| ≤ R) (hb : ∀ i ∈ S, |b (y i)| ≤ 1) :
    ‖∑ i ∈ S, u i * wave (a (x i) * b (y i))‖ ≤ gaussianRate * √R * B := by
  let a' (z : X) := if |a z| ≤ R then a z else 0
  let b' (z : Y) := if |b z| ≤ 1 then b z else 0
  have hc := wave_cost a' b' hr
    (by intro i;unfold a';split <;> simp_all;linarith)
    (by intro i;unfold b';split <;> simp_all)
  refine le_trans (le_of_eq (congrArg norm ?_)) (hc.test ht hB)
  exact sum_congr rfl fun i hi => by
    simp only [a',b',ite_eq_left (ha i hi),ite_eq_left (hb i hi)]

end Separation

end
end
end Cubics
