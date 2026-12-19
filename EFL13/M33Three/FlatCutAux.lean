module
public import EFL13.M33Three.FlatCutOverlap
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {a z u v : Fin 13}

theorem three_helpers (d : Data Q) (f : FourLow Q) (dx : degree Q x = 2)
    (du : degree Q u = 2) (dv : degree Q v = 2) (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v)
    (hu : u ∈ support Q x) (hv : v ∈ support Q x) (hx : x ∈ support Q x) :
    3 ≤ (helpers Q x).card := by
  have n : (normal Q).card = 5 := by
    simp only [FourLow,hist,Prod.mk.injEq] at f
    exact f.2.2.2.1
  have sub : ({x,u,v} : Line) ⊆ support Q x \ normal Q := by
    refine insert_subset (mem_sdiff.mpr ⟨hx,by simp [normal,dx]⟩)
      (insert_subset (mem_sdiff.mpr ⟨hu,by simp [normal,du]⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,by simp [normal,dv]⟩)))
  have ge := card_le_card sub
  rw [card_eq_three.mpr ⟨x,u,v,xu,xv,uv,rfl⟩] at ge
  have b := card_sdiff_add_card_inter (support Q x) (normal Q)
  rw [inter_comm,support_size d.lin x (d.pos x),dx] at b
  have c := card_sdiff_add_card_inter (normal Q) (support Q x)
  unfold helpers
  omega

theorem two_helpers (d : Data Q) (f : FourLow Q) (dx : degree Q x = 2)
    (dy : degree Q y = 2) (xy : x ≠ y) (m : T ∈ tri Q) (xt : x ∈ T) (yt : y ∈ T) :
    2 ≤ (helpers Q x).card := by
  have n : (normal Q).card = 5 := by
    simp only [FourLow,hist,Prod.mk.injEq] at f
    exact f.2.2.2.1
  have sub : ({x,y} : Line) ⊆ support Q x \ normal Q :=
    insert_subset (mem_sdiff.mpr ⟨in_support m xt xt,by simp [normal,dx]⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨in_support m xt yt,by simp [normal,dy]⟩))
  have ge := card_le_card sub
  rw [card_pair xy] at ge
  have b := card_sdiff_add_card_inter (support Q x) (normal Q)
  rw [inter_comm,support_size d.lin x (d.pos x),dx] at b
  have c := card_sdiff_add_card_inter (normal Q) (support Q x)
  unfold helpers
  omega

theorem tri_add (ok : Six S) (dx : (atPt S x).card ≤ 2)
    (dy : (atPt S y).card ≤ 2) (dz : (atPt S z).card ≤ 2) :
    Six (insert {z,x} (insert {y,z} (insert {x,y} S))) := by
  obtain ⟨c,hc⟩ := ok
  let F (p) := (atPt S p).image c
  have small {p} (hp : (atPt S p).card ≤ 2) : (F p).card ≤ 2 := card_image_le.trans hp
  have rich {p q} (hp : (atPt S p).card ≤ 2) (hq : (atPt S q).card ≤ 2) :
      2 ≤ ((F p ∪ F q)ᶜ).card := by
    have := small hp
    have := small hq
    have := card_union_le (F p) (F q)
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := TripleLow.distinct (rich dx dy) (rich dy dz)
    (rich dz dx) (TripleLow.union_three (F x) (F y) (F z) (small dx) (small dy) (small dz))
  have free {p q i} (m : i ∈ (F p ∪ F q)ᶜ) : Available S c {p,q} i :=
    free_pair (by rw [image_union]; exact mem_compl.mp m)
  exact Single.three hc (free hi) (free hj) (free hk) ij ik jk
end EFL13M33Three.Outside.Regular.FlatCut
