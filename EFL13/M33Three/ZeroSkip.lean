module
public import EFL13.M33Three.ZeroMiss
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

structure Skip (Q : Family) (F : Line) (h x : Fin 13) : Prop where
  high : h ∈ low Q 4
  fx : x ∈ F
  eq : ∀ p ∈ normal Q, p ∉ support Q h ↔ p = x

theorem skip (g : Frame Q F) (hh : h ∈ low Q 4) : ∃ x, Skip Q F h x := by
  obtain ⟨x,nx,eq⟩ := omitted_point g hh
  refine ⟨x,hh,?_,eq⟩
  by_contra no
  have n := hit_count g nx
  rw [ite_eq_right no] at n
  have full : hits Q x = low Q 4 := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [g.toData.sizes.2.2.2.2,n])
  exact (eq x nx).mpr rfl (mem_filter.mp (show h ∈ hits Q x by rw [full]; exact hh)).2

theorem Skip.different {i : Fin 13} (g : Frame Q F)
    (a : Skip Q F h x) (b : Skip Q F i y) (hi : h ≠ i) : x ≠ y := by
  rintro rfl
  have nx := g.inside a.fx
  have n := hit_count g nx
  rw [ite_eq_left a.fx] at n
  have small : (low Q 4 \ hits Q x).card ≤ 1 := by
    have sub : hits Q x ⊆ low Q 4 := filter_subset _ _
    rw [card_sdiff_of_subset sub,g.toData.sizes.2.2.2.2,n]
  apply hi
  apply card_le_one.mp small
  · exact mem_sdiff.mpr ⟨a.high,fun m => (a.eq x nx).mpr rfl (mem_filter.mp m).2⟩
  exact mem_sdiff.mpr ⟨b.high,fun m => (b.eq x nx).mpr rfl (mem_filter.mp m).2⟩

theorem Skip.forbid (a : Skip Q F h x) (g : Frame Q F)
    (tt : T ∈ tri Q) (th : h ∈ T) : x ∉ T :=
  fun xt => (a.eq x (g.inside a.fx)).mpr rfl (in_support tt th xt)

theorem Skip.real (a : Skip Q F h x) (g : Frame Q F)
    (ht : T ∈ Q) (two : T.card = 2) (th : h ∈ T) (ty : y ∈ T)
    (ny : y ∈ normal Q) : y = x := by
  apply (a.eq _ ny).mp
  intro ys
  obtain ⟨B,hb,yb⟩ := mem_biUnion.mp ys
  obtain ⟨bt,bh⟩ := mem_filter.mp hb
  have ne : B ≠ T := by
    intro e
    have := (mem_filter.mp bt).2
    rw [e,two] at this
    contradiction
  have eq := card_le_one.mp (g.lin B (mem_filter.mp bt).1 T ht ne)
    h (mem_inter.mpr ⟨bh,th⟩) y (mem_inter.mpr ⟨yb,ty⟩)
  have := (mem_filter.mp a.high).2
  have := (mem_filter.mp ny).2
  grind

theorem Skip.partner (a : Skip Q F h x) (g : Frame Q F) (fy : y ∈ F) (yx : y ≠ x) :
    ∃ p ∈ normal Q, p ∉ F ∧ ({h,y,p} : Line) ∈ tri Q := by
  have ys : y ∈ support Q h := by
    by_contra no
    exact yx ((a.eq y (g.inside fy)).mp no)
  obtain ⟨B,hb,yb⟩ := mem_biUnion.mp ys
  obtain ⟨bt,bh⟩ := mem_filter.mp hb
  change y ∈ B at yb
  have dh := (mem_filter.mp a.high).2
  have dy := (mem_filter.mp (g.inside fy)).2
  have hy : h ≠ y := by grind
  have sz := (mem_filter.mp bt).2
  obtain ⟨p,pb,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({h,y} : Line).card < B.card by rw [card_pair hy,sz]; decide)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have diff : B ≠ F := by
    rintro rfl
    have := (mem_filter.mp (g.inside bh)).2
    omega
  have pf := neighbour g.lin g.ft fy (x:=y) (y:=p) (L:=B)
  have eq : B = {h,y,p} := by
    refine (eq_of_subset_of_card_le (insert_subset bh (insert_subset yb (singleton_subset_iff.mpr pb))) ?_).symm
    rw [card_insert_of_notMem (by simp [hy,Ne.symm ne.1]),card_pair (Ne.symm ne.2),sz]
  exact ⟨p,unique_other g a.high bt bh pb ne.1,
    fun m => pf m (Ne.symm ne.2) (mem_erase.mpr ⟨diff,bt⟩) yb pb,eq ▸ bt⟩
end EFL13M33Three.Outside.Regular.Zero
