module
public import EFL13.M33Three.LeafFiveHall
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p : P} {B : PairMap} {T : Finset C} {b : Line → C}

theorem targets (size : L.card = 5) (small : (zoneOf Q c i).card ≤ 6)
    (keep : ∀ U ∈ tri Q, b U = c U) :
    2 ≤ (Lᶜ.filter fun y => i ∉ used (tri Q ∪ marked Q L B) b y).card := by
  have sub : Lᶜ \ zoneOf Q c i ⊆ Lᶜ.filter fun y => i ∉ used (tri Q ∪ marked Q L B) b y := by
    intro x h
    obtain ⟨out,n⟩ := mem_sdiff.mp h
    refine mem_filter.mpr ⟨out,?_⟩
    intro m
    obtain ⟨U,hu,r⟩ := mem_image.mp m
    obtain ⟨q,xu⟩ := mem_filter.mp hu
    rcases mem_union.mp q with t|t
    · exact n (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨t,(keep _ t).symm.trans r⟩,xu⟩)
    obtain ⟨_,_,a,ha,d,hd,rfl,_⟩ := mem_filter.mp t
    exact mem_compl.mp out ((insert_subset ha (singleton_subset_iff.mpr hd)) xu)
  apply le_trans _ (card_le_card sub)
  apply le_trans _ (le_card_sdiff (s:=zoneOf Q c i) (t:=Lᶜ))
  rw [card_compl,Fintype.card_fin,size]
  omega

theorem funds (lin : Linear Q) (low : 1 ≤ degree Q p)
    (big : 8 ≤ d (leftOver Q L B) p) (many : 4 ≤ T.card) (b : Line → C) :
    ∃ i ∈ T, i ∉ used (tri Q ∪ marked Q L B) b p := by
  have room : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) := pairs_bound lin p (by omega)
  have size := leftoverCount (Q:=Q) (L:=L) (B:=B) p
  apply exists_mem_notMem_of_card_lt_card
  have total : (used (tri Q ∪ marked Q L B) b p).card ≤ degree Q p + d (marked Q L B) p := by
    apply card_image_le.trans
    rw [atPt,filter_union]
    exact card_union_le _ _
  omega

theorem finishMarked (lin : Linear Q) (size : L.card = 5) (rest : ∀ x ∉ L, 3 ≤ degree Q x)
    (low : ∀ x ∈ L, 1 ≤ degree Q x)
    (ok : Paint (tri Q) c) (many : 4 ≤ T.card) (small : ∀ i ∈ T, (zoneOf Q c i).card ≤ 6)
    (s : Internal p L (link Q) (used (tri Q) c) B)
    (few : (active L (leftOver Q L B)).card ≤ 2)
    (cross : ∀ x ∈ active L (leftOver Q L B), neighbours (leftOver Q L B) x ⊆ Lᶜ) :
    ∃ f : Line → Fin 13, Valid ((tri Q ∪ marked Q L B) ∪ leftOver Q L B) f := by
  obtain ⟨b,hb,old⟩ := markPaint ok s
  have pair : Pairs (leftOver Q L B) := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint (tri Q ∪ marked Q L B) (leftOver Q L B) := by
    apply disjoint_left.mpr
    intro U u v
    have := (mem_filter.mp ((mem_union.mp u).resolve_right (mem_sdiff.mp v).2)).2
    have := pair _ v
    omega
  apply finishActive (T:=T) size hb pair dis _ _ few cross
  · intro x hx
    exact funds lin (low x (mem_filter.mp hx).1) (mem_filter.mp hx).2 many b
  · exact fun i hi => targets size (small i hi) old
  · intro x hx
    have := rest x hx
    have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
    have := leftoverCount (Q:=Q) (L:=L) (B:=B) x
    omega
  intro x hx y hy z hz m n
  obtain ⟨a,g⟩ := kept hx hy m
  obtain ⟨b,j⟩ := kept hx hz n
  exact s.gaps x hx y hy z hz a b g j
end Five
end EFL13M33Three.Outside.Regular.Leaf
