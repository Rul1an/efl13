module
public import EFL13.F2Q0.CoverSaturation
@[expose] public section

namespace EFLF2Q0
open Finset

def LookupCover : Prop :=
  ∀ k a b c : Nat, k ≤ 4 →
    a ∈ lookupOptions k → b ∈ lookupOptions k → c ∈ lookupOptions k →
    a &&& b = 0 → a &&& c = 0 → b &&& c = 0 →
    lookupSaturated k a b c = true →
    ∃ row ∈ coverAtlas, ∃ r c' s : Equiv.Perm Coord,
      ∀ p : Ticket, (lookupLayers k a b c p.2.2).testBit (4*p.1.val+p.2.1.val) = true →
        ticketIncluded row.layers (moveTicket r c' s p) = true

theorem template_cover_from_lookup (complete : LookupCover) : TemplateCover := by
  intro T maxT
  obtain ⟨r,c,s,maxU,diag0,maxc⟩ := maximal_normalize_first maxT
  let U := T.image (ticketEquiv r c s)
  let d := (layer U 0).card
  let a := layerMask U 1
  let b := layerMask U 2
  let e := layerMask U 3
  have hd : d ≤ 4 := matching_card (layer_matching maxU.1 0)
  have aok : a ∈ lookupOptions d := normalized_mem_lookupOptions maxU hd diag0 (by decide) (maxc 1)
  have bok : b ∈ lookupOptions d := normalized_mem_lookupOptions maxU hd diag0 (by decide) (maxc 2)
  have eok : e ∈ lookupOptions d := normalized_mem_lookupOptions maxU hd diag0 (by decide) (maxc 3)
  have ab : a &&& b = 0 := layerMask_and_eq_zero maxU.1 (by decide)
  have ae : a &&& e = 0 := layerMask_and_eq_zero maxU.1 (by decide)
  have be : b &&& e = 0 := layerMask_and_eq_zero maxU.1 (by decide)
  obtain ⟨row,hr,r',c',s',inc⟩ := complete d a b e hd aok bok eok ab ae be
    (normalized_lookupSaturated maxU hd diag0)
  have layersEq (k : Coord) : lookupLayers d a b e k = layerMask U k := by
    fin_cases k
    · exact (normalized_lookupDiag hd diag0).symm
    · rfl
    · rfl
    · rfl
  refine ⟨row,hr,r.trans r',c.trans c',s.trans s',fun p hp => ?_⟩
  let q := ticketEquiv r c s p
  have hq : q ∈ U := mem_image.mpr ⟨p,hp,rfl⟩
  apply inc q
  rw [layersEq]
  exact (layerMask_spec U q.1 q.2.1 q.2.2).mpr hq

end EFLF2Q0
