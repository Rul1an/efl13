module
public import EFL13.M33Three.LeafPadMove
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

theorem Choice.framed (s : Choice Q p L) (r : Transfer Q p L H R)
    (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (low : ∀ x, x ≠ p → 2 ≤ degree Q x) : Framed R := by
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp s.two
  refine ⟨∅,⟨by simp,by simp,by simp⟩,a,b,?_⟩
  intro x hx _
  have ne : x ≠ p := by rintro rfl; have := r.centre; omega
  have l := low x ne
  have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
  have hits := r.left x ne
  have two : degree Q x = 2 := by split at hits <;> omega
  have := eight lin cov cap two
  have m : x ∈ L := by by_contra miss; rw [ite_eq_right miss] at hits; omega
  have b : x ∈ weak Q ∩ L := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,two⟩,m⟩
  simpa [eq] using b

theorem Choice.many (s : Choice Q p L) (zero : degree Q p = 0)
    (r : Transfer Q p L H R) : 5 ≤ (ready H).card := by
  have sub : (weak Q ∩ L) ∪ (high Q \ L) ⊆ ready H := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with a|b
    · obtain ⟨m,n⟩ := mem_inter.mp a
      have := (mem_filter.mp m).2
      rw [r.right x (by grind),ite_eq_left n]
      omega
    obtain ⟨m,n⟩ := mem_sdiff.mp b
    have := (mem_filter.mp m).2
    rw [r.right x (by grind),ite_eq_right n]
    omega
  have dis : Disjoint (weak Q ∩ L) (high Q \ L) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
  have := card_le_card sub
  rw [card_union_of_disjoint dis,s.two] at this
  have := s.three
  omega

theorem edges (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (zero : degree Q p = 0) (s : Choice Q p L) : spokes p L ⊆ pairs Q := by
  intro T ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have ne : p ≠ x := fun e => s.out (e.symm ▸ hx)
  refine mem_filter.mpr ⟨(forced_pair lin cov ne).mpr ?_,by simp [ne]⟩
  rintro ⟨V,hV,pV,_,ge⟩
  have : 0 < degree Q p := card_pos.mpr ⟨V,mem_filter.mpr
    ⟨mem_filter.mpr ⟨hV,le_antisymm (cap _ hV) ge⟩,pV⟩⟩
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
