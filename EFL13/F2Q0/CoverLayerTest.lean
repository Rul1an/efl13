module
public import EFL13.F2Q0.CoverCandidates
public import EFL13.F2Q0.CoverLocal
@[expose] public section

namespace EFLF2Q0
open Finset

/-- A missing cell has a witness either in any symbol layer at the cell, or
in this symbol layer elsewhere in its row or column. -/
def layerSaturated (A : Coord → Finset Cell) : Prop :=
  ∀ i j k : Coord, (∃ s, (i,j) ∈ A s) ∨
    (∃ v, (i,v) ∈ A k) ∨ (∃ u, (u,j) ∈ A k)

theorem maximal_layers_saturated {T : Finset Ticket} (h : MaximalLatin T) :
    layerSaturated (layer T) := by
  intro i j k
  obtain ⟨q,hq,hc⟩ := ((maximalLatin_iff_local T).mp h).2 (i,j,k)
  rcases q with ⟨u,v,s⟩
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨s,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  · exact Or.inr (Or.inl ⟨v,mem_filter.mpr ⟨mem_univ _,hq⟩⟩)
  · exact Or.inr (Or.inr ⟨u,mem_filter.mpr ⟨mem_univ _,hq⟩⟩)

theorem latin_layers_disjoint {T : Finset Ticket} (h : Latin T) {k s : Coord} (ne : k ≠ s) :
    Disjoint (layer T k) (layer T s) := by
  rw [Finset.disjoint_left]
  intro p hk hs
  have a := (mem_filter.mp hk).2
  have b := (mem_filter.mp hs).2
  refine (latin_iff_no_conflict T).mp h _ a _ b ?_ (Or.inl ⟨rfl,rfl⟩)
  exact fun e => ne (congrArg (fun q : Ticket => q.2.2) e)

theorem normalized_layer_instance {T : Finset Ticket} (h : MaximalLatin T) :
    ∃ r c s : Equiv.Perm Coord, ∃ d : Nat,
      let U := T.image (ticketEquiv r c s)
      d ≤ 4 ∧ layer U 0 = diag d ∧
      (∀ j, layer U j ∈ matchingCandidates ∧ (layer U j).card ≤ d) ∧
      (∀ j k, j ≠ k → Disjoint (layer U j) (layer U k)) ∧ layerSaturated (layer U) := by
  obtain ⟨r,c,s,hm,diag0,maxc⟩ := maximal_normalize_first h
  let U := T.image (ticketEquiv r c s)
  refine ⟨r,c,s,(layer U 0).card,matching_card (layer_matching hm.1 0),diag0,?_,?_,?_⟩
  · exact fun j => ⟨matching_mem_candidates (layer_matching hm.1 j),maxc j⟩
  · exact fun _ _ ne => latin_layers_disjoint hm.1 ne
  · exact maximal_layers_saturated hm

end EFLF2Q0
