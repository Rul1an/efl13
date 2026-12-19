module
public import EFL13.M33Three.QuadNineModel
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open Cells
theorem Quad.seed4 (S : Quad F L) (n : (outer F L).card = 4)
    {x : Point} (two : 2 ≤ deg (outer F L) x) :
    ∃ D ∈ outer F L, ∃ G ∈ types3, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧ σ x = 0 ∧
      send σ ((outer F L).erase D) = model G := by
  obtain ⟨A,i,B,j,d⟩ := one_lt_card.mp (show 1 < (thru (outer F L) x).card from two)
  obtain ⟨a,xa⟩ := mem_thru.mp i
  obtain ⟨b,xb⟩ := mem_thru.mp j
  have sub : ({A,B} : Finset Line) ⊆ outer F L := by
    intro D m
    rcases mem_insert.mp m with rfl|u
    · exact a
    · exact (mem_singleton.mp u).symm ▸ b
  have size : (outer F L \ {A,B}).card = 2 := by rw [card_sdiff_of_subset sub,n];simp [d]
  obtain ⟨C,D,cd,e⟩ := card_eq_two.mp size
  have ce : C ∈ outer F L \ {A,B} := by rw [e];simp
  have de : D ∈ outer F L \ {A,B} := by rw [e];simp
  obtain ⟨c,off⟩ := mem_sdiff.mp ce
  obtain ⟨u,nin⟩ := mem_sdiff.mp de
  simp only [mem_insert,mem_singleton,not_or] at off nin
  have eq := sdiff_union_of_subset sub
  rw [e,union_comm] at eq
  have ident : (outer F L).erase D = {A,B,C} := by
    rw [← eq]
    ext W
    simp only [mem_erase,mem_union,mem_insert,mem_singleton]
    grind
  refine ⟨D,u,?_⟩
  have lin (U : Line) (u : U ∈ outer F L) (V : Line) (v : V ∈ outer F L) (ne : U ≠ V) :=
    S.g.linear U (mem_filter.mp (mem_filter.mp u).1).1 V (mem_filter.mp (mem_filter.mp v).1).1 ne
  rw [ident]
  rcases le_total (B ∩ C).card (A ∩ C).card with h|h
  · exact standard S.nine (exteriorSub a) (exteriorSub b) (exteriorSub c)
      (mem_filter.mp a).2 (mem_filter.mp b).2 (mem_filter.mp c).2 xa xb
      (lin _ a _ b d) (lin _ a _ c (Ne.symm off.1)) h
  · rw [insert_comm A B]
    exact standard S.nine (exteriorSub b) (exteriorSub a) (exteriorSub c)
      (mem_filter.mp b).2 (mem_filter.mp a).2 (mem_filter.mp c).2 xb xa
      (lin _ b _ a d.symm) (lin _ b _ c (Ne.symm off.2)) h

end EFL13M33Three.QuadNine
