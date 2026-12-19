module
public import EFL13.M33Three.ReserveRoom
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {X Y : Line} {w h : Fin 13}

theorem third (lin : Linear Q) (hx : X ∈ tri Q) (hy : Y ∈ tri Q)
    (hu : L ∈ tri Q) (u : L ≠ X) (v : L ≠ Y)
    (b : Balanced Q) (hw : w ∈ normal Q)
    (sx : X ⊆ (normal Q).erase w) (sy : Y ⊆ (normal Q).erase w)
    (sl : L ⊆ (normal Q).erase w) : (X ∩ Y).Nonempty := by
  by_contra no
  have empty : X ∩ Y = ∅ := by simpa using no
  have sz := card_union_add_card_inter X Y
  rw [empty,card_empty,(mem_filter.mp hx).2,(mem_filter.mp hy).2] at sz
  have eq := eq_of_subset_of_card_le (union_subset sx sy) (by rw [card_erase_of_mem hw,seven b]; omega)
  rw [← eq] at sl
  have le : L.card ≤ (L ∩ X).card + (L ∩ Y).card := by
    have le := card_union_le (L ∩ X) (L ∩ Y)
    rwa [← inter_union_distrib_left,inter_eq_left.mpr sl] at le
  have := lin L (mem_filter.mp hu).1 X (mem_filter.mp hx).1 u
  have := lin L (mem_filter.mp hu).1 Y (mem_filter.mp hy).1 v
  rw [(mem_filter.mp hu).2] at le
  omega

theorem meet_all (lin : Linear Q) (b : Balanced Q) (ht : T ∈ tri Q)
    (hh : h ∈ high Q) (ht' : h ∈ T)
    (xt : x ∈ T) (dx : degree Q x = 3) (yt : y ∈ T) (dy : degree Q y = 3) (xy : x ≠ y)
    (fx : (helpers Q x).card ≤ 1) (wx : w ∈ helpers Q x)
    (fy : (helpers Q y).card ≤ 1) (wy : w ∈ helpers Q y)
    (u : X ∈ (tri Q).erase T) (px : x ∈ X) (v : Y ∈ (tri Q).erase T) (py : y ∈ Y) :
    (X ∩ Y).Nonempty := by
  have count : (atPt ((tri Q).erase T) x).card = 2 := by
    have eq : atPt ((tri Q).erase T) x = (atPt (tri Q) x).erase T := by
      ext; simp [atPt]; tauto
    rw [eq,card_erase_of_mem (show T ∈ atPt (tri Q) x from mem_filter.mpr ⟨ht,xt⟩)]
    change degree Q x - 1 = 2
    omega
  obtain ⟨U,hu,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({X} : Family).card < (atPt ((tri Q).erase T) x).card by rw [count]; simp)
  have ux : U ≠ X := by simpa using n
  obtain ⟨uu,xu⟩ := mem_filter.mp hu
  have uy : U ≠ Y := fun e => neighbour lin ht xt yt xy uu xu (e.symm ▸ py)
  exact third lin (mem_erase.mp u).2 (mem_erase.mp v).2 (mem_erase.mp uu).2 ux uy b
    (mem_sdiff.mp wx).1 (crowded lin b ht xt dx hh ht' fx w wx u px)
    (crowded lin b ht yt dy hh ht' fy w wy v py) (crowded lin b ht xt dx hh ht' fx w wx uu xu)

theorem free_pair {c : Line → Fin 6} {i : Fin 6}
    (m : i ∉ (atPt A x ∪ atPt A w).image c) : Available A c {x,w} i := by
  intro L hl hit e
  obtain ⟨p,hp⟩ := hit
  obtain ⟨pu,pl⟩ := mem_inter.mp hp
  refine m (mem_image.mpr ⟨L,?_,e⟩)
  rw [mem_insert,mem_singleton] at pu
  rcases pu with rfl|rfl
  · exact mem_union_left _ (mem_filter.mpr ⟨hl,pl⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hl,pl⟩)

theorem shared (ok : Six A) (ax : (atPt A x).card ≤ 2) (ay : (atPt A y).card ≤ 2)
    (aw : (atPt A w).card ≤ 3) (meet : ∀ X ∈ atPt A x, ∀ Y ∈ atPt A y,
      X ≠ Y ∧ (X ∩ Y).Nonempty) : Six (insert {y,w} (insert {x,w} A)) := by
  obtain ⟨c,hc⟩ := ok
  let W := (atPt A w).image c
  let ban (p) := (atPt A p ∪ atPt A w).image c
  have small (p) (hp : (atPt A p).card ≤ 2) : (ban p).card < (univ : Finset (Fin 6)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (card_image_le.trans (card_union_le _ _)).trans_lt (by omega)
  obtain ⟨i,_,mi⟩ := exists_mem_notMem_of_card_lt_card (small x ax)
  obtain ⟨j,_,mj⟩ := exists_mem_notMem_of_card_lt_card (small y ay)
  have go (k l) (mk : k ∉ ban x) (ml : l ∉ ban y) (ne : k ≠ l) :
      Six (insert {y,w} (insert {x,w} A)) :=
    ⟨_,paint_add (paint_add hc (free_pair mk)) ((free_pair ml).next ne)⟩
  by_cases ne : i ≠ j
  · exact go i j mi mj ne
  have le : W.card ≤ 3 := card_image_le.trans aw
  obtain ⟨k,_,mk⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i W).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]; have := card_insert_le i W; omega)
  have ki : k ≠ i := fun e => mk (mem_insert.mpr (.inl e))
  by_cases a : k ∈ ban x
  · by_cases d : k ∈ ban y
    · obtain ⟨X,hx,cx⟩ := mem_image.mp a
      obtain ⟨Y,hy,cy⟩ := mem_image.mp d
      have xx := (mem_union.mp hx).resolve_right (fun h => mk (mem_insert_of_mem (mem_image.mpr ⟨X,h,cx⟩)))
      have yy := (mem_union.mp hy).resolve_right (fun h => mk (mem_insert_of_mem (mem_image.mpr ⟨Y,h,cy⟩)))
      obtain ⟨xy,hit⟩ := meet X xx Y yy
      exact (hc X (mem_filter.mp xx).1 Y (mem_filter.mp yy).1 xy hit (cx.trans cy.symm)).elim
    exact go i k mi d ki.symm
  exact go k j a mj (fun e => ki (e.trans (not_ne_iff.mp ne).symm))
end EFL13M33Three.Outside.Regular.Reserve
