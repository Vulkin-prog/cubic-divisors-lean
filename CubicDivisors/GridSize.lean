module

public import CubicDivisors.RowGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform multiplicities of the two projections -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

theorem OnColumn.moduli (hs : OnColumn f P s) (hf : f.Valid) (hp : 0 < P) :
    s.p ∈ Exchange.moduli (P/f.b) f.star := by
  have hb : (0:ℝ) < f.b := by exact_mod_cast hf.hb
  rw [Exchange.moduli_mem,dyad,mem_Ioc,Nat.floor_lt (by positivity),
    Nat.le_floor_iff (by positivity),div_lt_iff₀ hb,← mul_div_assoc,le_div_iff₀ hb,
    ZMod.isUnit_iff_coprime]
  exact ⟨⟨by linarith [hs.lo],by linarith [hs.hi]⟩,(hf.p_unit hs.cop).of_dvd_right hf.star_N⟩

structure Grid (f : Frame) (t₀ : ℕ) (H P E : ℝ)
    (S : Finset Line) (T : Finset Column) : Prop where
  valid : f.Valid
  rows : ∀ r ∈ S, OnLine f t₀ H r
  columns : ∀ s ∈ T, OnColumn f P s
  rs : ∀ t : ℤ, ((S.filter fun r => r.t = t).card:ℝ) ≤ E
  cs : ∀ p : ℕ, ((T.filter fun s => s.p = p).card:ℝ) ≤ E

namespace Grid
variable (h : Grid f t₀ H P E S T)
include h

theorem index_size (x : ℤ) :
    ((S.filter fun r => position f t₀ r = x).card:ℝ) ≤ E := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.rs (time f t₀ x))
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by rw [← hj,(h.rows i hi).time_eq]⟩

theorem rows_size (hH : 0 < H) : (S.card:ℝ) ≤ (1+4*(H/jump f))*E := by
  let I := S.image (position f t₀)
  have he (x : ℤ) (hx : x ∈ I) :
      low f t₀ H ≤ x ∧ (x:ℝ) ≤ low f t₀ H + 4*(H/jump f) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    rw [← length,add_sub_cancel]
    exact (h.rows _ hr).bounds
  have hh : (I.card:ℝ) ≤ 1+4*(H/jump f) := by
    refine (separated_count I (fun i => (i:ℝ))
      (by positivity : 0 ≤ 4*(H/jump f)) (by norm_num : (0:ℝ) < 1) he ?_).trans_eq (by ring)
    exact fun _ _ _ _ h => by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have hn := (Nat.cast_nonneg _).trans (h.rs 0)
  exact (count_fibres S I (position f t₀) (fun _ hi => mem_image_of_mem _ hi)
    (fun x _ => h.index_size x)).trans (mul_le_mul_of_nonneg_right hh hn)

theorem columns_size (hp : 0 < P) : (T.card:ℝ) ≤ 2*(P/f.b)*E := by
  have he := (Nat.cast_nonneg _).trans (h.cs 0)
  exact (count_fibres T (dyad (P/f.b)) Column.p (fun _ hs =>
    (Exchange.moduli_mem.mp ((h.columns _ hs).moduli h.valid hp)).1)
    (fun p _ => h.cs p)).trans (mul_le_mul_of_nonneg_right
      (Exchange.dyad_count (by positivity)) he)

end Grid

end Blocks

end
end
end Cubics
