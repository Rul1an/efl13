module
public import EFL13.M33Three.QuadNineForkLost
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

structure Arm (x : Point) (M : Line) (a b : Shade) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  ab : a ≠ b
  freeA : B.freeAt x a
  freeB : B.freeAt x b
  tags : ({a,b} : Edge) = B.edge x (M.erase x)
  absent : ∀ i, ({a,b} : Edge) ∉ B.grid x i

theorem arm (m : M ∈ thru (outer F L) x) : ∃ a b, B.Arm x M a b := by
  obtain ⟨g,t⟩ := mem_thru.mp m
  have two : (M.erase x).card = 2 := by rw [card_erase_of_mem t,(mem_filter.mp g).2]
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨ax,am⟩ := mem_erase.mp (show a ∈ M.erase x by rw [eq];simp)
  obtain ⟨bx,bm⟩ := mem_erase.mp (show b ∈ M.erase x by rw [eq];simp)
  have sub := exteriorSub g
  have sep {y z : Point} (u : y ∈ M) (v : z ∈ M) (h : y ≠ z) :
      B.tag x y ≠ B.tag x z := fun e => h (B.tagInj x (sub u) (sub v) e)
  have idn : ({B.tag x a,B.tag x b} : Edge) = B.edge x (M.erase x) := by
    rw [eq,edge,image_insert,image_singleton]
  refine ⟨_,_,fun e => sep am t ax (e.trans (B.tagZero x).symm),
    fun e => sep bm t bx (e.trans (B.tagZero x).symm),sep am bm ne,
    B.freeTag g t am ax.symm,B.freeTag g t bm bx.symm,idn,?_⟩
  intro i h
  rw [idn] at h
  obtain ⟨e,k,r⟩ := mem_image.mp h
  have v := B.P.edge B.S i
  have s := erase_subset x M
  have d := B.edgeInj x (v.inside _ k) (s.trans sub) r
  rcases mem_union.mp (B.S.onRows B.P i k) with l|l
  · have u := v.size _ k
    rw [(mem_filter.mp l).2] at u
    contradiction
  exact (mem_filter.mp l).2 M g (d.symm ▸ s)

theorem disjointArm (m : M ∈ thru (outer F L) x) (n : e ∈ thru (outer F L) x)
    (ne : M ≠ e) : Disjoint (B.edge x (M.erase x)) (B.edge x (e.erase x)) := by
  obtain ⟨g,t⟩ := mem_thru.mp m
  obtain ⟨h,u⟩ := mem_thru.mp n
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨i,p,rfl⟩ := mem_image.mp a
  obtain ⟨j,q,eq⟩ := mem_image.mp b
  have v := (mem_erase.mp p).2
  have w := (mem_erase.mp q).2
  have d := B.tagInj x (exteriorSub h w) (exteriorSub g v) eq
  exact ne (B.S.g.eq (mem_filter.mp (mem_filter.mp g).1).1
    (mem_filter.mp (mem_filter.mp h).1).1 (mem_erase.mp p).1 v t (d ▸ w) u)

end Setup
end EFL13M33Three.QuadNine.Fork
