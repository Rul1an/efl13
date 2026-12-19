module
public import EFL13.M33Three.LeafFourTrio
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem fourMany (three : L.card = 4) (few : (zoneOf Q c i).card ≤ 6)
    {b : Line → C} (keep : ∀ T ∈ tri Q, b T = c T) :
    Supply L (tri Q ∪ inside Q L) b i := by
  have sub : Lᶜ \ zoneOf Q c i ⊆ Lᶜ.filter fun p => i ∉ used (tri Q ∪ inside Q L) b p := by
    intro p hp
    obtain ⟨out,n⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨out,?_⟩
    intro m
    obtain ⟨T,ht,t⟩ := mem_image.mp m
    obtain ⟨j,pt⟩ := mem_filter.mp ht
    have u := (mem_union.mp j).resolve_right (fun k => mem_compl.mp out ((mem_filter.mp k).2 pt))
    exact n (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨u,(keep _ u).symm.trans t⟩,pt⟩)
  apply le_trans _ (card_le_card sub)
  apply le_trans _ (le_card_sdiff (s:=zoneOf Q c i) (t:=Lᶜ))
  rw [card_compl,Fintype.card_fin,three]
  omega

theorem fourFunds (lin : Linear Q) {T : Finset C} (many : 4 ≤ T.card)
    (b : Line → C) (x : P) (dx : 1 ≤ degree Q x) :
    d (tailPairs Q L) x ≤ 7 + (T \ used (tri Q ∪ inside Q L) b x).card := by
  have sub : atPt (inside Q L) x ⊆ atPt (pairs Q) x :=
    filter_subset_filter _ (filter_subset _ _)
  have eq : atPt (tailPairs Q L) x = atPt (pairs Q) x \ atPt (inside Q L) x := by
    ext A
    simp only [atPt,tailPairs,mem_filter,mem_sdiff]
    tauto
  have one : (atPt (tri Q) x).card = degree Q x := rfl
  have n : (used (tri Q ∪ inside Q L) b x).card ≤ degree Q x + (atPt (inside Q L) x).card := by
    apply card_image_le.trans
    rw [atPt,filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right one.le _)
  have le := pairs_bound lin x (by omega)
  have cut := le_card_sdiff (s:=used (tri Q ∪ inside Q L) b x) (t:=T)
  unfold d
  rw [eq,card_sdiff_of_subset sub]
  omega

theorem fourCovered {a b u v : P} (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (g : TwoTwo Q a b u v)
    (rest : ∀ x ∉ four a b u v, 3 ≤ degree Q x)
    (hi : count Q 3 ≤ 11) (six : Six (tri Q)) : Colorable Q := by
  let L := four a b u v
  obtain ⟨a₀,T,ok,many,small⟩ := light hi six
  obtain ⟨b₀,hb,old⟩ := internalFour g ok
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
  have ready : FourReady L H R b₀ T := by
    refine ⟨hb,pair,apart,cross,tail,fun i m => fourMany g.size (small i m) old,
      fun x hx => fourFunds lin many b₀ x (g.low x hx),?_,?_,?_⟩
    · intro A sub high
      by_cases big : 3 ≤ A.card
      · exact (trio g lin cov cap sub high big).1
      omega
    · intro A sub high big
      exact (trio g lin cov cap sub high big).2.1
    intro i _ big
    exact (trio g lin cov cap (A:=rows L H R b₀ i) (filter_subset _ _)
      (fun p hp => (mem_filter.mp hp).2.1) big).2.2
  obtain ⟨u₀,hu⟩ := finishFour g.size ready
  have sub : Q ⊆ H ∪ R := by
    intro U h
    by_cases two : U.card = 2
    · by_cases insideU : U ∈ inside Q L
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,two⟩,insideU⟩)
    have := sz U h
    have := cap U h
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩))
  refine ⟨fun U => u₀ U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hu p (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) e))

end EFL13M33Three.Outside.Regular.Leaf
