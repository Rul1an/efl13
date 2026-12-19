module
public import EFL13.M33Three.QuadNineFieldFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
variable {F : Family} {L : Line}
theorem Order4.outsideClique (T : Order4 F L) (S : Quad F L)
    (n : (outer F L).card = 3) (cov : (outer F L).biUnion id = outside L)
    (form : T.form = (4,2,2,2)) :
    support (T.R 1) ≠ support (T.R 2) ∨ support (T.R 1) ≠ support (T.R 3) := by
  by_contra! same
  simp only [Order4.form,Prod.mk.injEq] at form
  let V := support (T.R 1)
  have size : V.card = 4 := by unfold V; rw [(T.edge S 1).card,form.2.1]
  have inc (i) (eq : V = support (T.R i)) : T.R i ⊆ V.powersetCard 2 := by
    intro e he
    rw [eq]
    exact mem_powersetCard.mpr ⟨fun _ h => mem_biUnion.mpr ⟨e,he,h⟩,(T.edge S i).size e he⟩
  have all : T.R 1 ∪ T.R 2 ∪ T.R 3 = V.powersetCard 2 := by
    apply eq_of_subset_of_card_le (union_subset (union_subset (inc 1 rfl) (inc 2 same.1)) (inc 3 same.2))
    have off : Disjoint (T.R 1 ∪ T.R 2) (T.R 3) :=
      disjoint_union_left.mpr ⟨T.apart S (by decide),T.apart S (by decide)⟩
    rw [card_union_of_disjoint off,card_union_of_disjoint (T.apart S (by decide : (1 : Fin 4) ≠ 2)),
      form.2.1,form.2.2.1,form.2.2.2,card_powersetCard,size]
    decide
  have pick (x : Point) (h : x ∈ V) : ∃ M ∈ outer F L, x ∈ M := by
    apply mem_biUnion.mp
    change x ∈ (outer F L).biUnion id
    rw [cov]
    exact (T.edge S 1).subset h
  choose! g hg xg using pick
  have inj : Set.InjOn g (↑V : Set Point) := by
    intro x hx y hy eq
    by_contra ne
    have e : ({x,y} : Line) ∈ T.R 1 ∪ T.R 2 ∪ T.R 3 := by
      rw [all]
      exact mem_powersetCard.mpr ⟨by
        intro u hu
        rcases mem_insert.mp hu with rfl|v
        · exact hx
        exact (mem_singleton.mp v).symm ▸ hy,card_eq_two.mpr ⟨x,y,ne,rfl⟩⟩
    have blocked (i : Fin 4) (m : ({x,y} : Line) ∈ T.R i) : False := by
      obtain ⟨M,hm,h⟩ := mem_image.mp m
      obtain ⟨u,t⟩ := mem_thru.mp hm
      have a : x ∈ M \ L := by rw [h];simp
      have b : y ∈ M \ L := by rw [h];simp
      obtain ⟨w,d⟩ := mem_filter.mp (mem_filter.mp (hg x hx)).1
      have same := S.g.eq (mem_filter.mp u).1 w ne (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
        (xg x hx) (eq.symm ▸ xg y hy)
      exact disjoint_left.mp d (same ▸ t) (T.anchor i).property
    simp only [mem_union] at e
    exact e.elim (fun h => h.elim (blocked 1) (blocked 2)) (blocked 3)
  have le : V.card ≤ (outer F L).card := card_le_card_of_injOn g (fun x m => hg x m) inj
  omega

theorem Quad.thirteenDifferent (S : Quad F L) (fail : ¬Colorable F)
    (disjoint : ¬Crossing F L) (n : count F 3 = 13) :
    ∃ T : Order4 F L, T.form = (4,2,2,2) ∧
      (support (T.R 1) ≠ support (T.R 2) ∨ support (T.R 1) ≠ support (T.R 3)) := by
  obtain ⟨k,cov,T,form⟩ := S.thirteenForm fail disjoint n
  exact ⟨T,form,T.outsideClique S k cov form⟩
end EFL13M33Three.QuadNine
