module
public import EFL13.Outer8.Names
public import EFL13.Outer8.All
@[expose] public section
namespace EFLOuter8
open Finset
theorem low_complete (F : System) (g : Space F) (low : (high F).card ≤ 1) :
    ∃ (p : Equiv.Perm Pt), ∃ n ∈ lowSpaces, move p F = sys n.2 := by
  obtain ⟨p,r,mem,canon⟩ := atlas_complete (bulk F) (packed g)
  have eq : move p F = fill (sys r) := by
    calc
      move p F = move p (fill (bulk F)) := congrArg (move p) (recover g)
      _ = fill (sys r) := (fill_move p _).trans (congrArg fill canon)
  have bound : (high (fill (sys r))).card ≤ 1 := by rw [← eq,high_map,card_map];exact low
  obtain ⟨n,hs,test⟩ := (named r mem).resolve_left (by omega)
  exact ⟨p,n,hs,eq.trans test⟩
end EFLOuter8
