module
public import EFL13.M33Three.FiveExtend13
@[expose] public section

namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset

private def packNineFour : Fin 9 ⊕ Fin 4 → Fin 13
  | .inl i => ⟨i.val,by omega⟩
  | .inr j => ⟨9+j.val,by omega⟩

private theorem packNineFourInj : Function.Injective packNineFour := by
  intro a b eq
  cases a <;> cases b <;> simp only [packNineFour,Fin.mk.injEq] at eq <;> first | omega | congr 1; omega

theorem nineFour {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (x : Fin 13) (dx : degree Q x = 3) (reg : ∀ y, y ≠ x → degree Q y = 4)
    (P : Family) (sub : P ⊆ atPt (pairs Q) x) (pc : P.card = 3)
    (c : Line → Fin 9) (ok : Valid (tri Q ∪ P) c) : Colorable Q := by
  let F := pairs Q \ P
  have pq : P ⊆ pairs Q := fun _ h => (mem_filter.mp (sub h)).1
  have split (p : Fin 13) :
      (atPt F p).card + (atPt P p).card = (atPt (pairs Q) p).card := by
    have d : Disjoint (atPt F p) (atPt P p) := by
      exact disjoint_left.mpr fun _ l m =>
        (mem_sdiff.mp (mem_filter.mp l).1).2 (mem_filter.mp m).1
    rw [← card_union_of_disjoint d]
    congr 1
    ext L
    simp only [atPt,F,mem_union,mem_filter,mem_sdiff]
    by_cases h : L ∈ P
    · simp [h,pq h]
    simp [h]
  have atx : atPt P x = P := by
    exact Subset.antisymm (filter_subset _ _) (fun _ m =>
      mem_filter.mpr ⟨m,(mem_filter.mp (sub m)).2⟩)
  have short : (atPt F x).card ≤ 3 := by
    have le := pairs_bound lin x (by omega)
    have h := split x
    rw [atx,pc] at h
    omega
  have other (p : Fin 13) (ne : p ≠ x) :
      (atPt F p).card + (atPt P p).card ≤ 4 := by
    rw [split]
    have := reg p ne
    have := pairs_bound lin p (by omega)
    omega
  have room (p : Fin 13) : (atPt F p).card ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    by_cases h : p = x
    · subst p
      omega
    have := other p h
    omega
  have full (p : Fin 13) (hp : (atPt F p).card = Fintype.card (Fin 4)) :
      (atPt (tri Q ∪ P) p).card ≤ 4 := by
    rw [Fintype.card_fin] at hp
    have ne : p ≠ x := by rintro rfl; omega
    have h := other p ne
    have deg : (atPt (tri Q) p).card = 4 := reg p ne
    rw [atPt,filter_union]
    apply (card_union_le _ _).trans
    change (atPt (tri Q) p).card + (atPt P p).card ≤ 4
    omega
  have dis : Disjoint (tri Q ∪ P) F := by
    apply disjoint_left.mpr
    intro L l m
    obtain ⟨p,n⟩ := mem_sdiff.mp m
    have := (mem_filter.mp ((mem_union.mp l).resolve_right n)).2
    have := (mem_filter.mp p).2
    omega
  have eq : tri Q ∪ P ∪ F = Q := by
    refine Subset.antisymm (union_subset (union_subset (filter_subset _ _)
      (pq.trans (filter_subset _ _))) (sdiff_subset.trans (filter_subset _ _))) ?_
    intro L l
    by_cases p : L ∈ P
    · exact mem_union_left _ (mem_union_right _ p)
    have := sz L l
    have := cap L l
    rcases (show L.card = 3 ∨ L.card = 2 by omega) with e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨l,e⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,e⟩,p⟩)
  obtain ⟨f,hf,_⟩ := absorbCard (tri Q ∪ P) F c ok dis
    (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2) room (by
      intro p q _ dp dq
      rw [Fintype.card_fin]
      have := full p dp
      have := full q dq
      omega)
  rw [eq] at hf
  refine ⟨fun T => packNineFour (f T.val),?_⟩
  rintro A B ne ⟨p,hp,hq⟩ same
  exact ne (Subtype.ext (hf p (mem_filter.mpr ⟨A.property,hp⟩)
    (mem_filter.mpr ⟨B.property,hq⟩) (packNineFourInj same)))

end EFL13M33Three.Outside.Regular
