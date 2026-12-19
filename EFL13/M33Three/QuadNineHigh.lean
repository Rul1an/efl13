module
public import EFL13.M33Three.QuadNineOuter
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line}
def ExtCapacity (F : Finset Line) (L : Line) :=
  ∀ e ∈ E F L, max (BKW.degL (E F L) e.1) (BKW.degR (E F L) e.2) +
    (thru (outer F L) e.2).card ≤ 4

theorem Quad.highFinish (S : Quad F L) (bank : Bank (outside L)) (H : Line → Fin 4)
    (proper : OutsideProper F L H) (cap : ExtCapacity F L) : Colorable F := by
  obtain ⟨T⟩ := S.order
  obtain ⟨p,u,h⟩ := bank.reduce S.nine T.R (T.edge S)
    (T.apart S (by decide)) (T.apart S (by decide))
  have rainbow (a : Point) (ha : a ∈ L) : Rainbow p u (pairsAt F L a) := by
    have rb := h.rain (T.index a)
    unfold Order4.R at rb
    rw [T.back a ha] at rb
    exact rb
  let allowed (e : Point × Point) := univ \ (thru (outer F L) e.2).image H
  have large (e) (m : e ∈ E F L) :
      max (BKW.degL (E F L) e.1) (BKW.degR (E F L) e.2) ≤ (allowed e).card := by
    have le := cap e m
    unfold allowed
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_univ,Fintype.card_fin]
    have n : ((thru (outer F L) e.2).image H).card ≤ (thru (outer F L) e.2).card := card_image_le
    omega
  obtain ⟨b,hb,diff⟩ := BKW.list_edge_colouring (E F L) allowed large
  refine Vacancy.finish S.g S.hl (combined F L p u H)
    (fun _ m _ n ne touch => S.combine h.lab rainbow proper m n ne touch) (fun e => high (b e)) ?_ ?_
  · intro e he
    have on := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    rcases mem_union.mp hit with left|right
    · obtain ⟨M,mem,eq⟩ := mem_image.mp left
      have off : M ∉ outer F L := by
        intro o
        exact disjoint_left.mp (mem_filter.mp (mem_filter.mp o).1).2 (mem_thru.mp mem).2 on
      rw [combined,ite_eq_right off] at eq
      exact away _ _ _ _ _ eq.symm
    · obtain ⟨M,mem,eq⟩ := mem_image.mp right
      unfold combined at eq
      split at eq
      · next o =>
          exact (mem_sdiff.mp (hb e he)).2
            (mem_image.mpr ⟨M,mem_thru.mpr ⟨o,(mem_thru.mp mem).2⟩,high_inj eq⟩)
      · exact away _ _ _ _ _ eq.symm
  · intro e he f hf ne touch same
    exact diff _ he _ hf ne touch (high_inj same)
end EFL13M33Three.QuadNine
