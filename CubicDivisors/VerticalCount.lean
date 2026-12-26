module

public import CubicDivisors.IndexClasses
public import CubicDivisors.VerticalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform sublevel count on each vertical fibre -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

def Slice (B C₁ D : ℤ) (d : ℕ) (T : ℝ) (i : ℤ × ℤ) : Prop :=
  IsCoprime i.1 i.2 ∧ (d:ℤ) ∣ idx B C₁ D i.1 i.2 ∧ |((idx B C₁ D i.1 i.2:ℤ):ℝ)| ≤ T^3

def Cover (B C₁ D : ℤ) (K : ℝ) (W : Finset ℝ) := ∀ (T : ℝ) (u v : ℤ), 0 < T →
  |((idx B C₁ D u v:ℤ):ℝ)| ≤ T^3 →
    ∃ r ∈ W, |(u:ℝ)-r*v| ≤ K*width T |(v:ℝ)|

def classes (B C₁ D : ℤ) (d : ℕ) (W : Finset ℝ) :=
  W ×ˢ res (indexPoly B C₁ D) d

theorem vertical (hw : Cover B C₁ D K W) (hK : 1 ≤ K) (hd : 0 < d)
    (ht : 0 < T) (hs : ∀ i ∈ S₀, Slice B C₁ D d T i ∧ i.2 = v) :
    (S₀.card:ℝ) ≤ (classes B C₁ D d W).card * (1+2*K*width T |(v:ℝ)| / d) := by
  let L := K*width T |(v:ℝ)|
  have hL : 0 ≤ L := mul_nonneg (by linarith) (width_nonneg ht.le _)
  let P (i : ℤ × ℤ) (p : ℝ × ℕ) :=
    |(i.1:ℝ)-p.1*v| ≤ L ∧ i.1 ≡ (p.2:ℤ)*v [ZMOD (d:ℤ)]
  let A := classes B C₁ D d W
  have hc : ∀ i ∈ S₀, ∃ p ∈ A, P i p := by
    rintro ⟨u,v'⟩ hi
    obtain ⟨⟨hp,hdv,hw'⟩,he⟩ := hs _ hi
    change v' = v at he
    subst v'
    obtain ⟨r,hr,hc⟩ := hw T u v ht hw'
    obtain ⟨j,hj,hj'⟩ := primitive_class hd hp hdv
    exact ⟨(r,j),mem_product.mpr ⟨hr,hj⟩,hc,hj'⟩
  let C := 1+2*L/d
  refine (cover_bound _ A P hc (fun _ => C) ?_).trans_eq ?_
  · intro p _
    let _ : DecidablePred (fun i => P i p) := fun i => Classical.propDecidable (P i p)
    apply separated_count _ (fun i => (i.1:ℝ)) (a := p.1*v-L)
      (by positivity : 0 ≤ 2*L) (by positivity : 0 < (d:ℝ))
    · intro i hi
      have hh := abs_le.mp (mem_filter.mp hi).2.1
      constructor <;> linarith
    · intro i hi j hj hne
      obtain ⟨hi,_,h₁⟩ := mem_filter.mp hi
      obtain ⟨hj,_,h₂⟩ := mem_filter.mp hj
      exact apart ((ZMod.intCast_eq_intCast_iff ..).mpr (h₁.trans h₂.symm))
        (fun h => hne (Prod.ext h ((hs _ hi).2.trans (hs _ hj).2.symm)))
  · rw [sum_const,nsmul_eq_mul]
    unfold C L A
    ring

end Summation

end
end
end Cubics
