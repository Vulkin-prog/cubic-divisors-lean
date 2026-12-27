module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Half-open boxes in a finite real product -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mesh

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {x y a b : ι → ℝ} {v u : ι → ℕ}
variable {n : ℕ} {R ε : ℝ} {V : Set (ι → ℝ)} {G : (ι → ℝ) → ℝ}

def cell (a b : ι → ℝ) := Set.univ.pi fun i => Set.Ioc (a i) (b i)
def cube (ι : Type*) := cell (0:ι → ℝ) 1
def grid (ι : Type*) [Fintype ι] (n : ℕ) := Fintype.piFinset (fun _ : ι => range (n+1))
def lower (n : ℕ) (v : ι → ℕ) (i : ι) := (v i:ℝ)/(n+1)
def upper (n : ℕ) (v : ι → ℕ) (i : ι) := ((v i:ℝ)+1)/(n+1)
def tile (n : ℕ) (v : ι → ℕ) := cell (lower n v) (upper n v)
def address (n : ℕ) (x : ι → ℝ) (i : ι) := ⌈x i*(n+1)⌉₊ - 1
def indexSet (V : Set (ι → ℝ)) (n : ℕ) :=
  (grid ι n).filter fun v => upper n v ∈ V

omit [Fintype ι] in
theorem mem_cell : x ∈ cell a b ↔ ∀ i, a i < x i ∧ x i ≤ b i := Set.mem_univ_pi

omit [Fintype ι] in
theorem mem_cube : x ∈ cube ι ↔ ∀ i, 0 < x i ∧ x i ≤ 1 := mem_cell

theorem mem_grid : v ∈ grid ι n ↔ ∀ i, v i < n+1 := by
  simp only [grid,Fintype.mem_piFinset,mem_range]

theorem sides (hv : v ∈ grid ι n) (i : ι) :
    0 ≤ lower n v i ∧ lower n v i ≤ upper n v i ∧ upper n v i ≤ 1 := by
  have he : (v i:ℝ)+1 ≤ n+1 := by
    exact_mod_cast (show v i+1 ≤ n+1 from mem_grid.mp hv i)
  unfold lower upper
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_one_of_le₀ he (by positivity)⟩

theorem tile_subset (hv : v ∈ grid ι n) : tile n v ⊆ cube ι := by
  intro x hx
  refine mem_cube.mpr fun i => ?_
  have h := mem_cell.mp hx i
  exact ⟨(sides hv i).1.trans_lt h.1,h.2.trans (sides hv i).2.2⟩

omit [Fintype ι] in
theorem upper_mem (n : ℕ) (v : ι → ℕ) : upper n v ∈ tile n v :=
  mem_cell.mpr fun _ => ⟨(div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)+1)).mpr
    (by linarith),le_rfl⟩

theorem address_mem (hx : x ∈ cube ι) (n : ℕ) : address n x ∈ grid ι n := by
  refine mem_grid.mpr fun i => ?_
  have he : ⌈x i*(n+1)⌉₊ ≤ n+1 := Nat.ceil_le.mpr (by
    push_cast;exact mul_le_of_le_one_left (by positivity) (mem_cube.mp hx i).2)
  unfold address
  omega

omit [Fintype ι] in
theorem tile_address (hx : x ∈ cube ι) (n : ℕ) : x ∈ tile n (address n x) := by
  refine mem_cell.mpr fun i => ?_
  have he := (mem_cube.mp hx i).1
  have hp := Nat.ceil_pos.mpr (by positivity : 0 < x i*(n+1))
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [lower,upper,div_lt_iff₀ hn,le_div_iff₀ hn,← Nat.lt_ceil,
    show (address n x i:ℝ)+1 = ((address n x i+1:ℕ):ℝ) by push_cast;rfl,← Nat.ceil_le]
  unfold address;omega

omit [Fintype ι] in
theorem unique_tile (hx : x ∈ tile n v) : v = address n x := by
  ext i
  obtain ⟨hl,hu⟩ := mem_cell.mp hx i
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h₀ := Nat.lt_ceil.mpr ((div_lt_iff₀ hn).mp hl)
  have h₁ : ⌈x i*(n+1)⌉₊ ≤ v i+1 := Nat.ceil_le.mpr (by
    rw [Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ hn).mp hu)
  unfold address;omega

end Mesh

end
end
end Cubics
