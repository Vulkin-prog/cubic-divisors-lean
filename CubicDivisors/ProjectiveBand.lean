module

public import CubicDivisors.ProjectiveGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One denominator range for the primitive-pair area estimate -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

theorem band_count {r : ℝ} {a : ℤ} {c : Bool} (hd : 0 < d) (hu : 0 < U)
    (ht : 0 < T) (hk : 0 ≤ K)
    (h : ∀ i ∈ S₀, IsCoprime i.1 i.2 ∧ U ≤ |(i.2:ℝ)| ∧ |(i.2:ℝ)| ≤ 2*U ∧
      decide (0 < i.2) = c ∧ i.1 ≡ a*i.2 [ZMOD (d:ℤ)] ∧ |dir i-r| ≤ K*T^2/U^2) :
    (S₀.card:ℝ) ≤ 1 + 8*K*T^2/d := by
  refine (separated_count S₀ dir (a := r-K*T^2/U^2)
    (by positivity : 0 ≤ 2*(K*T^2/U^2)) (by positivity : 0 < (d:ℝ)/(4*U^2)) ?_ ?_).trans_eq ?_
  · intro i hi
    have hh := abs_le.mp (h i hi).2.2.2.2.2
    constructor <;> linarith
  · intro i hi j hj hne
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := h i hi
    obtain ⟨j₁,j₂,j₃,j₄,j₅,_⟩ := h j hj
    have hx : i.2 ≠ 0 := by intro e;rw [e] at h₂;simp at h₂;linarith
    have hy : j.2 ≠ 0 := by intro e;rw [e] at j₂;simp at j₂;linarith
    exact projective_gap h₁ j₁ hx hy (by simpa using h₄.trans j₄.symm)
      h₅ j₅ h₃ j₃ hu hne
  · field_simp
    ring

theorem dyadic_count (hw : Cover B C₁ D K W) (hK : 1 ≤ K) (hd : 0 < d)
    (ht : 0 < T) (hu : 0 < U)
    (hs : ∀ i ∈ S₀, Slice B C₁ D d T i ∧ U ≤ |(i.2:ℝ)| ∧ |(i.2:ℝ)| ≤ 2*U) :
    (S₀.card:ℝ) ≤ 2*(classes B C₁ D d W).card * (1+8*K*T^2/d) := by
  let P (i : ℤ × ℤ) (p : Bool × ℝ × ℕ) :=
    decide (0 < i.2) = p.1 ∧ i.1 ≡ (p.2.2:ℤ)*i.2 [ZMOD (d:ℤ)] ∧
      |dir i-p.2.1| ≤ K*T^2/U^2
  let A := univ (α := Bool) ×ˢ classes B C₁ D d W
  have hc : ∀ i ∈ S₀, ∃ p ∈ A, P i p := by
    intro i hi
    obtain ⟨⟨hp,hdv,hw'⟩,hl,_⟩ := hs i hi
    obtain ⟨r,hr,hc⟩ := hw T i.1 i.2 ht hw'
    obtain ⟨j,hj,hj'⟩ := primitive_class hd hp hdv
    exact ⟨(_,r,j),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hr,hj⟩⟩,
      rfl,hj',dir_near ht (by linarith) hu hl hc⟩
  refine (cover_bound _ A P hc (fun _ => 1+8*K*T^2/d) ?_).trans_eq ?_
  · intro p _
    let _ : DecidablePred (fun i => P i p) := fun i => Classical.propDecidable (P i p)
    apply band_count (r := p.2.1) (a := (p.2.2:ℤ)) (c := p.1) hd hu ht (by linarith)
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact ⟨(hs _ hi).1.1,(hs _ hi).2.1,(hs _ hi).2.2,hp⟩
  · simp [A,mul_add]

end Summation

end
end
end Cubics
