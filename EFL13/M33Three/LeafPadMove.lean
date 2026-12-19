module
public import EFL13.M33Three.LeafPadExtract
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
theorem Choice.move (s : Choice Q p L) (edges : spokes p L ⊆ pairs Q) :
    Transfer Q p L (tri Q ∪ spokes p L) (pairs Q \ spokes p L) := by
  have out := s.out
  have left (x : P) :
      d (pairs Q \ spokes p L) x + d (spokes p L) x = d (pairs Q) x := by
    have sub : atPt (spokes p L) x ⊆ atPt (pairs Q) x := filter_subset_filter _ edges
    have eq : atPt (pairs Q \ spokes p L) x = atPt (pairs Q) x \ atPt (spokes p L) x := by
      ext T
      simp only [atPt,mem_filter,mem_sdiff]
      tauto
    unfold d
    rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  constructor
  · have eq : atPt (spokes p L) p = spokes p L := by
      apply filter_true_of_mem
      intro T h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp
    have n : d (spokes p L) p = 6 := by
      rw [d,eq,spokes,card_image_iff.mpr _,s.six]
      intro x hx y _ h
      change ({p,x} : Line) = {p,y} at h
      have m : x ∈ ({p,y} : Line) := h ▸ (show x ∈ ({p,x} : Line) by simp)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (fun e => out (e ▸ hx)))
    have := left p
    have sub : neighbours (pairs Q) p ⊆ univ.erase p := by
      intro x hx
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      have := (mem_filter.mp (near.mp hx)).2
      simp at this
    have le := (Leaf.reach (R:=pairs Q) (fun _ h => (mem_filter.mp h).2) p).trans (card_le_card sub)
    rw [card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin] at le
    omega
  · intro x ne
    rw [← spokeDegree (L:=L) ne]
    exact left x
  intro x ne
  have dis : Disjoint (atPt (tri Q) x) (atPt (spokes p L) x) := by
    apply disjoint_left.mpr
    intro T ht hu
    have := (mem_filter.mp (mem_filter.mp ht).1).2
    have := (mem_filter.mp (edges (mem_filter.mp hu).1)).2
    omega
  rw [← spokeDegree (L:=L) ne]
  unfold d atPt
  rw [filter_union]
  exact card_union_of_disjoint dis


end Pad
end EFL13M33Three.Outside.Regular.Leaf
