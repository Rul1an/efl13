module
public import EFL13.F2Q0.CoverAtlas
public import EFL13.F2Q0.CoverPerm
@[expose] public section

namespace EFLF2Q0
open Finset EFL13Geometry

/-- The finite obligation: every maximal partial Latin square relabels into an atlas row. -/
def TemplateCover : Prop :=
  ∀ T : Finset Ticket, MaximalLatin T →
    ∃ row ∈ coverAtlas, ∃ r c s : Equiv.Perm Coord,
      ∀ p ∈ T, ticketIncluded row.layers (moveTicket r c s p) = true

/-- For the intersecting branch, transport original point names to an atlas row. -/
theorem intersecting_reaches_row (complete : TemplateCover) {Q : Family}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (noQuads : count Q 4 = 0)
    {e : Equiv.Perm (Fin 13)} (norm : normalized Q false e) :
    ∃ row ∈ coverAtlas, ∃ e' : Equiv.Perm (Fin 13),
      ∀ a, masked Q e' a → a ∈ row.active := by
  obtain ⟨T,mt,sub⟩ := maximal_for_family (masked_linear lin e)
  obtain ⟨row,rw,r,c,s,choose⟩ := complete T mt
  let e' := e.trans (coordPerm r c s)
  have base := normalized_base (normalized_perm norm r c s) size lin cap noQuads
  have ticket (p : Ticket) (hp : masked Q e' (ticketMask p)) :
      ticketIncluded row.layers p = true := by
    have old := masked_move_ticket e r c s p hp
    have yes := choose _ (sub _ old)
    have back : moveTicket r c s (moveTicket r.symm c.symm s.symm p) = p := by
      rcases p with ⟨a,b,c⟩
      simp [moveTicket]
    rwa [back] at yes
  refine ⟨row,rw,e',fun a ha => ?_⟩
  have m := List.mem_toFinset.mpr (selected_row base ticket a ha)
  rw [row.domain] at m
  exact List.mem_toFinset.mp m

theorem f2q0_from_rows (complete : TemplateCover) {Q : Family}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 2) (noQuads : count Q 4 = 0)
    (disjointColor : ∀ F : Nat → Prop, EFLTree.Linear 13 F →
      (∀ a, F a → a ∈ active00) → EFLTree.Colourable 13 13 F)
    (rows : ∀ row ∈ coverAtlas, ∀ F : Nat → Prop, EFLTree.Linear 13 F →
      (∀ a, F a → a ∈ row.active) → EFLTree.Colourable 13 13 F) :
    EFL13Completion.Colorable Q := by
  obtain ⟨apart,e,norm⟩ := normalize_F2Q0 lin fives
  cases apart
  · obtain ⟨row,hr,e',incl⟩ := intersecting_reaches_row complete size lin cap noQuads norm
    exact color_of_masked e' (rows row hr _ (masked_linear lin e') incl)
  · exact color_of_masked e (disjointColor _ (masked_linear lin e)
      (disjoint_row (normalized_base norm size lin cap noQuads)))

end EFLF2Q0
