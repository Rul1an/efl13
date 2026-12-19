module
public import EFL13.M33Three.LeafInside
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem initialWide (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (three : L.card = 3) (leaves : ∀ x ∈ L, degree Q x = 1) : Wide L (tailPairs Q L) := by
  intro p hp q hq pq
  by_contra! no
  have within (x) (hx : x ∈ L) :
      ∃ U ∈ Q, x ∈ U ∧ p ∈ U ∧ q ∈ U := by
    obtain ⟨U,eq⟩ := card_eq_one.mp (leaves x hx)
    have insideU (y) (hy : y ∉ L) (n : y ∉ neighbours (tailPairs Q L) x) :
        U ∈ Q ∧ x ∈ U ∧ y ∈ U := by
      have ne : x ≠ y := fun e => hy (e ▸ hx)
      have off : ({x,y} : Line) ∉ Q := by
        intro h
        exact n (near.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,by simp [ne]⟩,
          fun m => hy ((mem_filter.mp m).2 (by simp))⟩))
      obtain ⟨V,hV,xv,yv,size⟩ := not_not.mp (mt (forced_pair lin cov ne).mpr off)
      have m : V ∈ (tri Q).filter (x ∈ ·) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hV,le_antisymm (cap _ hV) size⟩,xv⟩
      rw [eq,mem_singleton] at m
      subst V
      exact ⟨hV,xv,yv⟩
    obtain ⟨a,b,c⟩ := insideU p hp (no x hx).1
    exact ⟨U,a,b,c,(insideU q hq (no x hx).2).2.2⟩
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨U,u,_,pu,qu⟩ := within x hx
  have sub : L ⊆ U := by
    intro y hy
    obtain ⟨V,v,yv,pv,qv⟩ := within y hy
    have eq : U = V := by
      by_contra ne
      exact disjoint_left.mp (punctured_disjoint lin p u v pu pv ne)
        (mem_erase.mpr ⟨pq.symm,qu⟩) (mem_erase.mpr ⟨pq.symm,qv⟩)
    rw [eq]
    exact yv
  have le := (card_le_card (insert_subset pu sub)).trans (cap _ u)
  rw [card_insert_of_notMem hp,three] at le
  omega

theorem initialMany (three : L.card = 3) (few : (zoneOf Q c i).card ≤ 6)
    {b : Line → C} (keep : ∀ T ∈ tri Q, b T = c T) :
    Many L (tri Q ∪ inside Q L) b i := by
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

theorem initialFunds (lin : Linear Q) {T : Finset C} (many : 4 ≤ T.card)
    (b : Line → C) (x : P) (dx : degree Q x = 1) :
    d (tailPairs Q L) x ≤ 7 + (T \ used (tri Q ∪ inside Q L) b x).card := by
  have sub : atPt (inside Q L) x ⊆ atPt (pairs Q) x :=
    filter_subset_filter _ (filter_subset _ _)
  have eq : atPt (tailPairs Q L) x = atPt (pairs Q) x \ atPt (inside Q L) x := by
    ext A
    simp only [atPt,tailPairs,mem_filter,mem_sdiff]
    tauto
  have one : (atPt (tri Q) x).card = 1 := dx
  have n : (used (tri Q ∪ inside Q L) b x).card ≤ 1 + (atPt (inside Q L) x).card := by
    apply card_image_le.trans
    rw [atPt,filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right one.le _)
  have le := pairs_bound lin x (by omega)
  have cut := le_card_sdiff (s:=used (tri Q ∪ inside Q L) b x) (t:=T)
  unfold d
  rw [eq,card_sdiff_of_subset sub]
  omega

end EFL13M33Three.Outside.Regular.Leaf
