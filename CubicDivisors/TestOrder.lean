module

public import CubicDivisors.TestEquality
public import CubicDivisors.OrderMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating labels at a moving threshold -/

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

theorem Test.order (ht : Test S x y u B) (k : ℕ) (a : X → ℕ) (b : Y → ℕ)
    (ha : ∀ i ∈ S, a (x i) < 2^k) (hb : ∀ i ∈ S, b (y i) < 2^k) :
    Test S x y (fun i => if a (x i) < b (y i) then u i else 0) (k*B) := by
  induction k generalizing a b with
  | zero =>
    intro f g _ _
    have he (i) (hi : i ∈ S) : ¬ a (x i) < b (y i) := by
      have := hb i hi
      rw [pow_zero] at this
      omega
    rw [sum_eq_zero (fun i hi => by simp only [ite_eq_right (he i hi),zero_mul])]
    simp
  | succ k ih =>
    let a' (z : X) := a z / 2
    let b' (z : Y) := b z / 2
    have hu := ih a' b'
      (fun i hi => (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by simpa only [pow_succ] using ha i hi))
      (fun i hi => (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by simpa only [pow_succ] using hb i hi))
    have hv := (ht.equal a' b').only_left_right (fun z => a z % 2 = 0) (fun z => b z % 2 = 1)
    rw [Nat.cast_succ,add_mul,one_mul]
    apply (hu.add hv).congr
    intro i _
    have he := compare_halves (a (x i)) (b (y i))
    unfold a' b'
    split_ifs <;> first | omega | simp

theorem Test.between (ht : Test S x y u B) (k : ℕ) (a c : X → ℕ) (b : Y → ℕ)
    (hb : ∀ i ∈ S, b (y i) < 2^k) :
    Test S x y (fun i => if a (x i) < b (y i) ∧ b (y i) ≤ c (x i) then u i else 0)
      (2*k*B) := by
  let bound (z : ℕ) := min z (2^k-1)
  have he (z : ℕ) : bound z < 2^k := by
    have := Nat.two_pow_pos k
    unfold bound;omega
  have ha := ht.order k (fun z => bound (a z)) b (fun _ _ => he _) hb
  have hc := ht.order k (fun z => bound (max (a z) (c z))) b (fun _ _ => he _) hb
  rw [mul_assoc,two_mul]
  apply (ha.sub hc).congr
  intro i hi
  have hh := hb i hi
  unfold bound
  split_ifs <;> first | omega | simp

end Separation

end
end
end Cubics
