module
public import EFL13.F2Q0.CoverJoin
public import EFL13.F2Q0.CoverLayerTest
@[expose] public section

namespace EFLF2Q0
open Finset

/-- Finite verification target after the leading layer has been fixed. -/
def NormalizedLayerCover : Prop :=
  ∀ d ≤ 4, ∀ A : Coord → Finset Cell, A 0 = diag d →
    (∀ j, A j ∈ matchingCandidates ∧ (A j).card ≤ d) →
    (∀ j k, j ≠ k → Disjoint (A j) (A k)) → layerSaturated A →
    ∃ row ∈ coverAtlas, ∃ r c s : Equiv.Perm Coord,
      ∀ p : Ticket, (p.1,p.2.1) ∈ A p.2.2 →
        ticketIncluded row.layers (moveTicket r c s p) = true

theorem templateCover_of_normalized (ready : NormalizedLayerCover) : TemplateCover := by
  intro T hT
  obtain ⟨r,c,s,d,hd,diag0,candidates,apart,sat⟩ := normalized_layer_instance hT
  obtain ⟨row,hr,r',c',s',included⟩ :=
    ready d hd (layer (T.image (ticketEquiv r c s))) diag0 candidates apart sat
  refine ⟨row,hr,r.trans r',c.trans c',s.trans s',fun p hp => ?_⟩
  let q := ticketEquiv r c s p
  have hq : (q.1,q.2.1) ∈ layer (T.image (ticketEquiv r c s)) q.2.2 :=
    mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨p,hp,rfl⟩⟩
  exact included q hq

end EFLF2Q0
