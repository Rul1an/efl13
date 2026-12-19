module
public import EFL13.M33Three.QuadNineCrossEnd
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset

private theorem singleDistinct (I J : Finset Shade) (ni : I.Nonempty) (nj : J.Nonempty)
    (both : 2 ≤ (I ∪ J).card) : ∃ i ∈ I, ∃ j ∈ J, i ≠ j := by
  obtain ⟨i,hi⟩ := ni
  obtain ⟨j,hj⟩ := nj
  by_contra! h
  have same : ∀ a ∈ I ∪ J, a = i := by
    intro a ha
    rcases mem_union.mp ha with m|m
    · exact (h a m j hj).trans (h i hi j hj).symm
    · exact (h i hi a m).symm
  have small : (I ∪ J).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => (same a ha).trans (same b hb).symm
  omega

private theorem singleFilter {α : Type} [DecidableEq α] (X : Board)
    (f : Cell → α) (a : α) (inj : Set.InjOn f (↑X : Set Cell)) :
    X.card ≤ (X.filter (fun w => f w ≠ a)).card + 1 := by
  have small : (X.filter (fun w => ¬f w ≠ a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨n,d⟩ := mem_filter.mp hy
    exact inj m n ((not_ne_iff.mp e).trans (not_ne_iff.mp d).symm)
  have size := card_filter_add_card_filter_not (s := X) (fun w => f w ≠ a)
  omega

theorem singleChoice (X : Board) (I J : Finset Shade) (z : Point) (k : ℕ)
    (fx : Set.InjOn Prod.fst (↑X : Set Cell)) (ix : Set.InjOn Prod.snd (↑X : Set Cell))
    (nx : 8 ≤ X.card + 3*k) (ni : 4 ≤ I.card + k) (nj : J.Nonempty)
    (both : 3 ≤ (I ∪ J).card) (short : k = 1 ∨ k = 2) :
    ∃ i ∈ I, ∃ j ∈ J, i ≠ j ∧ ∃ D ⊆ X,
      (∀ w ∈ D, w.1 ≠ z ∧ w.2 ≠ i) ∧ 5 ≤ D.card + 2*k := by
  let A := X.filter (fun w => w.1 ≠ z)
  have a : X.card ≤ A.card + 1 := singleFilter X Prod.fst z fx
  -- Keep one cell even in the tight case k = 2.
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < A.card by omega)
  have lo := pred_card_le_card_erase (s := I) (a := w.2)
  have total := pred_card_le_card_erase (s := I ∪ J) (a := w.2)
  have sub : (I ∪ J).erase w.2 ⊆ I.erase w.2 ∪ J := by
    intro c hc
    obtain ⟨ne,m⟩ := mem_erase.mp hc
    rcases mem_union.mp m with t|t
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,t⟩)
    · exact mem_union_right _ t
  have le := card_le_card sub
  obtain ⟨i,hi,j,hj,diff⟩ := singleDistinct (I.erase w.2) J
    (card_pos.mp (by omega)) nj (by omega)
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  let D := A.filter (fun v => v.2 ≠ i)
  have ax : A ⊆ X := filter_subset _ _
  have da : D ⊆ A := filter_subset _ _
  have size : A.card ≤ D.card + 1 :=
    singleFilter A Prod.snd i (fun _ m _ n => ix (ax m) (ax n))
  have pos : 0 < D.card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,ne.symm⟩⟩
  refine ⟨i,hi,j,hj,diff,D,da.trans ax,?_,by omega⟩
  intro v hv
  exact ⟨(mem_filter.mp (da hv)).2,(mem_filter.mp hv).2⟩

end EFL13M33Three.QuadNine
