module
public import EFL13.M33Three.LeafSquare
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem fourPalette (A B U V : Finset C) (a : A.card ≤ 1) (b : B.card ≤ 1)
    (u : U.card ≤ 2) (v : V.card ≤ 2) : LocalFour A B U V := by
  by_cases free : ∃ r : C, r ∉ A ∪ B ∪ U ∪ V
  · obtain ⟨r,m⟩ := free
    exact sameColour A B U V a b u v r m
  have full : 6 ≤ (A ∪ B ∪ U ∪ V).card := card_le_card
    (show (univ : Finset C) ⊆ A ∪ B ∪ U ∪ V from fun p _ => by_contra fun n => free ⟨p,n⟩)
  have := card_union_le A B
  have := card_union_le (A ∪ B) U
  have := card_union_le (A ∪ B ∪ U) V
  have ab : Disjoint A B := card_union_eq_card_add_card.mp (by omega)
  have abu : Disjoint (A ∪ B) U := card_union_eq_card_add_card.mp (by omega)
  have abuv : Disjoint (A ∪ B ∪ U) V := card_union_eq_card_add_card.mp (by omega)
  obtain ⟨a',ea⟩ := card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨b',eb⟩ := card_eq_one.mp (show B.card = 1 by omega)
  obtain ⟨x,y,nxy,eu⟩ := card_eq_two.mp (show U.card = 2 by omega)
  obtain ⟨w,z,nwz,ev⟩ := card_eq_two.mp (show V.card = 2 by omega)
  subst A B U V
  simp only [disjoint_union_left,disjoint_singleton_left,disjoint_insert_left,
    mem_insert,mem_singleton,not_or] at ab abu abuv
  refine ⟨x,a',z,b',y,w,?_⟩
  simp only [mem_union,mem_singleton,mem_insert,not_or]
  grind

end EFL13M33Three.Outside.Regular.Leaf
