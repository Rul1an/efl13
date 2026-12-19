module
public import EFL13.M33Three.LeafStart
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem covered (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (three : L.card = 3)
    (leaves : ∀ x ∈ L, degree Q x = 1) (rest : ∀ x ∉ L, 3 ≤ degree Q x)
    (hi : count Q 3 ≤ 11) (six : Six (tri Q)) : Colorable Q := by
  obtain ⟨a,T,ok,many,small⟩ := light hi six
  obtain ⟨b,hb,old⟩ := initialPaint three leaves ok (Subset.refl (inside Q L))
  let H := tri Q ∪ inside Q L
  let R := tailPairs Q L
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have apart : Disjoint H R := by
    apply disjoint_left.mpr
    intro U hu r
    have := (mem_filter.mp ((mem_union.mp hu).resolve_right (mem_sdiff.mp r).2)).2
    have := pair _ r
    omega
  have cross : Across L R := by
    intro p hp q hq
    apply mem_compl.mpr
    intro m
    obtain ⟨e,n⟩ := mem_sdiff.mp (near.mp hq)
    exact n (mem_filter.mpr ⟨e,insert_subset hp (singleton_subset_iff.mpr m)⟩)
  have tail (x) (hx : x ∉ L) : d R x ≤ 6 := by
    have dp := rest x hx
    have le : d R x ≤ 13 - (2 * degree Q x + 1) :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (pairs_bound lin x (by omega))
    omega
  have ready : Ready L H R b T := ⟨hb,pair,apart,cross,tail,
    fun i m => initialMany three (small i m) old,fun x hx => initialFunds lin many b x (leaves x hx),
    fun _ _ _ => initialWide lin cov cap three leaves⟩
  obtain ⟨u,hu⟩ := finish three ready
  have sub : Q ⊆ H ∪ R := by
    intro U h
    by_cases two : U.card = 2
    · by_cases insideU : U ∈ inside Q L
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,two⟩,insideU⟩)
    have := sz U h
    have := cap U h
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩))
  refine ⟨fun U => u U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hu p (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) e))

end EFL13M33Three.Outside.Regular.Leaf
