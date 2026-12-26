module

public import CubicDivisors.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact reconstruction of a triple from any compatible row and column -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

theorem reroute (hc : Context F H P h) (hr : Left F H h u r) (hs : Right F P u s)
    (hi : Link i u r s) (hps : s.p.Coprime r.m) :
    route F H h i = ⟨u,r,s⟩ := by
  let g := initial F H h r.m (r.z%r.m)
  have he : u.f.base = g.1.base :=
    (congrArg Frame.base hr.chosen).trans (change_base g.1 _)
  have hn := base_pos (hr.valid hc)
  have hw : Split i.d (u.f.base*r.m) u.f.b s.p := by
    rw [hi.d,split_criterion hn hr.b_pos hr.m_pos]
    exact ⟨hr.outside,hs.cop,hps⟩
  have hd : 0 < i.d := by rw [hi.d];exact Exchange.dyad_pos hs.dd
  rw [he] at hw
  obtain ⟨h₁,h₂⟩ := (factors_spec hd _).unique hw hd
  rw [route,hi.lower,hi.m]
  change dispatch g i = _
  unfold dispatch
  dsimp only
  rw [hi.m,h₁,h₂,hi.first,hi.second]
  have ha : change g.1 u.f.b = u.f := hr.chosen.symm
  have hb : g.2 = r.t := hr.t.symm
  rw [ha,hb,← hr.t₀,← hr.θ,← hr.k]

theorem join (hc : Context F H P h) (hr : Left F H h u r) (hs : Right F P u s)
    (hps : s.p.Coprime r.m) :
    ∃ i ∈ sources F (H^3) P, route F H h i = ⟨u,r,s⟩ := by
  have hp := (Nat.coprime_mul_iff_right.mp hs.cop).2
  obtain ⟨z,hz,h₁,h₂⟩ := combine (hps.mul_right hp).symm hr.root hs.root
  rw [mul_assoc] at hz
  exact ⟨⟨r.m,u.f.b*s.p,z⟩,mem_sources.mpr ⟨hr.dm,hs.dd,hz⟩,
    reroute hc hr hs ⟨rfl,rfl,h₁,h₂⟩ hps⟩

theorem Link.unique (hi : Link i u r s) (hi' : Link i' u r s)
    (hs : Right F P u s) (hp : s.p.Coprime r.m)
    (hx : i ∈ sources F (H^3) P) (hy : i' ∈ sources F (H^3) P) :
    i = i' := by
  have h₁ := (mem_sources.mp hx).2.2
  have h₂ := (mem_sources.mp hy).2.2
  rw [hi.m,hi.d,← mul_assoc] at h₁
  rw [hi'.m,hi'.d,← mul_assoc] at h₂
  have hc := (hp.mul_right (Nat.coprime_mul_iff_right.mp hs.cop).2).symm
  have he := reduce_inj hc h₁ h₂ (hi.first.trans hi'.first.symm)
    (hi.second.trans hi'.second.symm)
  exact (congrArg₂ (fun m d => Triple.mk m d i.z) (hi.m.trans hi'.m.symm)
    (hi.d.trans hi'.d.symm)).trans (congrArg (Triple.mk i'.m i'.d) he)

end Expansion

end
end
end Cubics
