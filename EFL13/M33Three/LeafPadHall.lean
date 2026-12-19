module
public import EFL13.M33Three.LeafPadList
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

theorem matchSlots (s : Plan Q D) (zero : degree Q p = 0) (top : ∀ x, degree Q x ≤ 4)
    (hi : ∀ i, (zoneOf Q c i).card ≤ 9) (few : (busy Q c).card ≤ 2) :
    ∃ f : C ⊕ C → P, Function.Injective f ∧ ∀ j, f j ∈ slot Q p c D j := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (slot Q p c D)).mp
  intro J
  let A := J.biUnion (slot Q p c D)
  have size := card_toLeft_add_card_toRight (u:=J)
  have left : J.toLeft.card ≤ 6 := card_le_univ _
  have right : J.toRight.card ≤ 6 := card_le_univ _
  change J.card ≤ A.card
  by_cases large : 5 ≤ J.toLeft.card
  · have sub : univ.erase p ⊆ A := by
      intro x hx
      have := top x
      exact demand x (mem_erase.mp hx).1 (by omega)
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin] at le
    omega
  have two := s.two
  have small := s.few
  have three := s.three
  have total := s.total
  obtain ⟨single,triple⟩ := reach hi few p D J
  change 1 ≤ J.toLeft.card → 3 ≤ A.card at single
  change 3 ≤ J.toLeft.card → 6 ≤ A.card at triple
  by_cases w : weak Q ⊆ A
  · by_cases h : high Q ⊆ A
    · have dis : Disjoint (weak Q) (high Q) := by
        apply disjoint_left.mpr
        intro x hx hy
        have := (mem_filter.mp hx).2
        have := (mem_filter.mp hy).2
        omega
      have n := card_le_card (union_subset w h)
      rw [card_union_of_disjoint dis] at n
      omega
    have j : J.toRight ⊆ D := by
      intro i m
      by_contra n
      apply h
      intro x hx
      exact mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
    have l : J.toLeft.card ≤ 3 := by
      by_contra! more
      apply h
      intro x hx
      have d := (mem_filter.mp hx).2
      exact demand x (by grind) (by omega)
    have := card_le_card j
    have := card_le_card w
    omega
  have j : J.toRight ⊆ Dᶜ := by
    intro i m
    apply mem_compl.mpr
    intro n
    apply w
    intro x hx
    exact mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
  have l : J.toLeft.card ≤ 2 := by
    by_contra! more
    apply w
    intro x hx
    have d := (mem_filter.mp hx).2
    exact demand x (by grind) (by omega)
  by_cases non : J.toRight.Nonempty
  · obtain ⟨i,m⟩ := non
    have n := mem_compl.mp (j m)
    have h : high Q ⊆ A := fun _ hx =>
      mem_biUnion.mpr ⟨.inr i,mem_toRight.mp m,by simpa [slot,n] using hx⟩
    have := card_le_card j
    have := card_le_card h
    omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
