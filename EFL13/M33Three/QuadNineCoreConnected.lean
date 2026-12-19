module
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section

namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset

/-- A nonempty subfamily closed at every incident point contains all triples.
Each side of a nontrivial separation would occupy at least seven points. -/
theorem connected {Q S : Family} (lin : Linear Q) (sub : S ⊆ tri Q) (non : S.Nonempty)
    (low : ∀ p, 3 ≤ degree Q p)
    (full : ∀ p, (atPt S p).card = 0 ∨ (atPt S p).card = degree Q p) : S = tri Q := by
  let A := S.biUnion id
  have active {p : Fin 13} (hp : p ∈ A) {T : Line} (ht : T ∈ tri Q) (pt : p ∈ T) : T ∈ S := by
    obtain ⟨U,hu,pu⟩ := mem_biUnion.mp hp
    have pos : 0 < (atPt S p).card :=
      card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,pu⟩⟩
    have inc : atPt S p ⊆ atPt (tri Q) p := filter_subset_filter _ sub
    have eq := eq_of_subset_of_card_le inc ((full p).resolve_left pos.ne').ge
    have m : T ∈ atPt S p := by
      rw [eq]
      exact mem_filter.mpr ⟨ht,pt⟩
    exact (mem_filter.mp m).1
  have bound (p : Fin 13) : 7 ≤ (support Q p).card := by
    have := low p
    rw [support_size lin p (by omega)]
    omega
  obtain ⟨U,hu⟩ := non
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [(mem_filter.mp (sub hu)).2]; decide)
  have xa : x ∈ A := mem_biUnion.mpr ⟨U,hu,hx⟩
  have inside : support Q x ⊆ A := by
    intro p hp
    obtain ⟨T,ht,pt⟩ := mem_biUnion.mp hp
    obtain ⟨tq,xt⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨T,active xa tq xt,pt⟩
  have large := (bound x).trans (card_le_card inside)
  refine Subset.antisymm sub ?_
  intro T ht
  by_contra miss
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp ht).2]; decide)
  have outside : support Q y ⊆ Aᶜ := by
    intro p hp
    obtain ⟨W,hw,pw⟩ := mem_biUnion.mp hp
    obtain ⟨wq,yw⟩ := mem_filter.mp hw
    apply mem_compl.mpr
    intro pa
    have ya : y ∈ A := mem_biUnion.mpr ⟨W,active pa wq pw,yw⟩
    exact miss (active ya ht hy)
  have other := (bound y).trans (card_le_card outside)
  rw [card_compl,Fintype.card_fin] at other
  omega

end EFL13M33Three.Outside.Regular.Core14
