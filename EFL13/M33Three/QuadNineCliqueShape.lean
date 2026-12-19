module
public import EFL13.M33Three.QuadNineFieldClique
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
variable {F : Family} {L : Line}

theorem Order4.cliqueSize (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2)) : (support (T.R 1)).card = 4 := by
  simp only [Order4.form,Prod.mk.injEq] at form
  rw [(T.edge S 1).card,form.2.1]

theorem Order4.cliqueSubset (T : Order4 F L) (S : Quad F L) :
    support (T.R 1) ⊆ outside L := (T.edge S 1).subset

theorem Order4.cliquePairs (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3)) :
    T.R 1 ∪ T.R 2 ∪ T.R 3 = (support (T.R 1)).powersetCard 2 := by
  have size := T.cliqueSize S form
  simp only [Order4.form,Prod.mk.injEq] at form
  let V := support (T.R 1)
  change V.card = 4 at size
  change T.R 1 ∪ T.R 2 ∪ T.R 3 = V.powersetCard 2
  have inc (i) (eq : V = support (T.R i)) : T.R i ⊆ V.powersetCard 2 := by
    intro e he
    rw [eq]
    exact mem_powersetCard.mpr ⟨fun _ h => mem_biUnion.mpr ⟨e,he,h⟩,(T.edge S i).size e he⟩
  apply eq_of_subset_of_card_le (union_subset (union_subset (inc 1 rfl) (inc 2 eq12)) (inc 3 eq13))
  have off : Disjoint (T.R 1 ∪ T.R 2) (T.R 3) :=
    disjoint_union_left.mpr ⟨T.apart S (by decide),T.apart S (by decide)⟩
  rw [card_union_of_disjoint off,card_union_of_disjoint (T.apart S (by decide : (1 : Fin 4) ≠ 2)),
    form.2.1,form.2.2.1,form.2.2.2,card_powersetCard,size]
  decide

theorem Order4.cliquePair (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3))
    {x y : Point} (hx : x ∈ support (T.R 1)) (hy : y ∈ support (T.R 1)) (ne : x ≠ y) :
    ({x,y} : Line) ∈ T.R 1 ∪ T.R 2 ∪ T.R 3 := by
  rw [T.cliquePairs S form eq12 eq13]
  refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨x,y,ne,rfl⟩⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|e
  · exact hx
  exact (mem_singleton.mp e).symm ▸ hy

theorem Order4.cliqueOuter (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3))
    (M : LL.Line) (hm : M ∈ outer F L) : (M ∩ support (T.R 1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xm,xv⟩ := mem_inter.mp hx
  obtain ⟨ym,yv⟩ := mem_inter.mp hy
  by_contra ne
  have e := T.cliquePair S form eq12 eq13 xv yv ne
  have blocked (i : Fin 4) (m : ({x,y} : Line) ∈ T.R i) : False := by
    obtain ⟨N,hn,h⟩ := mem_image.mp m
    obtain ⟨u,t⟩ := mem_thru.mp hn
    have a : x ∈ N \ L := by rw [h];simp
    have b : y ∈ N \ L := by rw [h];simp
    obtain ⟨w,d⟩ := mem_filter.mp (mem_filter.mp hm).1
    have same := S.g.eq (mem_filter.mp u).1 w ne (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 xm ym
    exact disjoint_left.mp d (same ▸ t) (T.anchor i).property
  simp only [mem_union] at e
  exact e.elim (fun h => h.elim (blocked 1) (blocked 2)) (blocked 3)

theorem Order4.cliqueLong (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3))
    (e : LL.Line) (he : e ∈ T.R 0) : (e ∩ support (T.R 1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xe,xv⟩ := mem_inter.mp hx
  obtain ⟨ye,yv⟩ := mem_inter.mp hy
  by_contra ne
  have pair := T.cliquePair S form eq12 eq13 xv yv ne
  have same : ({x,y} : LL.Line) = e := by
    apply eq_of_subset_of_card_le
    · exact insert_subset xe (singleton_subset_iff.mpr ye)
    · rw [(T.edge S 0).size e he,card_eq_two.mpr ⟨x,y,ne,rfl⟩]
  have off : Disjoint (T.R 0) (T.R 1 ∪ T.R 2 ∪ T.R 3) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨T.apart S (by decide),T.apart S (by decide)⟩,T.apart S (by decide)⟩
  exact disjoint_left.mp off he (same ▸ pair)

end EFL13M33Three.QuadNine
