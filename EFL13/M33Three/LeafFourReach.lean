module
public import EFL13.M33Three.LeafFourPalette
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

def Range (L : Line) (R : Family) (A : Line) :=
  ∀ p ∉ L, ∃ x ∈ A, p ∈ neighbours R x
def Supply (L : Line) (H : Family) (c : Line → C) (i : C) :=
  3 ≤ (Lᶜ.filter fun p => i ∉ used H c p).card

theorem fourColumn (four : L.card = 4) (pair : Pairs R) (cross : Across L R)
    (openC : Supply L H c i) (sub : A ⊆ L) (high : ∀ x ∈ A, 8 ≤ d R x)
    (few : A.card ≤ 3) (wide : 3 ≤ A.card → Range L R A) :
    ∃ f : P → P, Set.InjOn f ↑A ∧ ∀ x ∈ A,
      f x ∉ L ∧ ({x,f x} : Line) ∈ R ∧ i ∉ used H c (f x) := by
  let D := Lᶜ.filter (fun p => i ∉ used H c p)
  let B := fun a : A => neighbours R a.val ∩ D
  have size : 3 ≤ D.card := openC
  have hall : ∀ I : Finset A, I.card ≤ (I.biUnion B).card := by
    intro I
    have small : I.card ≤ 3 := (card_le_univ I).trans (by
      rw [Fintype.card_coe]; exact few)
    by_cases full : I.card = 3
    · have eq : 3 ≤ A.card := by
        have := card_le_univ I; rw [Fintype.card_coe] at this; omega
      have all : I = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,Fintype.card_coe,full]; exact few)
      have inc : D ⊆ I.biUnion B := by
        intro p hp
        obtain ⟨x,hx,t⟩ := wide eq p (mem_compl.mp (mem_filter.mp hp).1)
        exact mem_biUnion.mpr ⟨⟨x,hx⟩,by rw [all]; simp,mem_inter.mpr ⟨t,hp⟩⟩
      exact small.trans (size.trans (card_le_card inc))
    by_cases zero : I.card = 0
    · omega
    obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0 < I.card)
    have le := card_le_card (show neighbours R a ∩ D ⊆ I.biUnion B from
      fun _ h => mem_biUnion.mpr ⟨a,ma,h⟩)
    have u := card_le_card (show neighbours R a ∪ D ⊆ Lᶜ from
      union_subset (cross a (sub a.property)) (filter_subset _ _))
    rw [card_compl,Fintype.card_fin,four] at u
    have sum := card_union_add_card_inter (neighbours R a) D
    have n := (high a a.property).trans (reach pair a)
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let f := fun x => if h : x ∈ A then g ⟨x,h⟩ else x
  have atA (x) (hx : x ∈ A) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    rw [atA x hx,atA y hy] at e
    exact congrArg Subtype.val (inj e)
  intro x hx
  rw [atA x hx]
  obtain ⟨a,b⟩ := mem_inter.mp (ok ⟨x,hx⟩)
  obtain ⟨d,e⟩ := mem_filter.mp b
  exact ⟨mem_compl.mp d,near.mp a,e⟩


structure FourReady (L : Line) (H R : Family) (c : Line → C) (T : Finset C) : Prop where
  valid : Valid H c
  pair : Pairs R
  dis : Disjoint H R
  cross : Across L R
  rest : ∀ x ∉ L, d R x ≤ 6
  offers : ∀ i ∈ T, Supply L H c i
  funds : ∀ x ∈ L, d R x ≤ 7 + (T \ used H c x).card
  few : ∀ A : Line, A ⊆ L → (∀ p ∈ A, 8 ≤ d R p) → A.card ≤ 3
  strict : ∀ A : Line, A ⊆ L → (∀ p ∈ A, 8 ≤ d R p) → 3 ≤ A.card → ∃ p ∈ A, d R p ≤ 8
  wide : ∀ i ∈ T, 3 ≤ (rows L H R c i).card → Range L R (rows L H R c i)

theorem priorityFour (L : Line) (H R : Family) (c : Line → C) {T : Finset C} (pos : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, 3 ≤ (rows L H R c j).card → 3 ≤ (rows L H R c i).card := by
  by_cases some : ∃ j ∈ T, 3 ≤ (rows L H R c j).card
  · obtain ⟨j,h,e⟩ := some
    exact ⟨j,h,fun _ _ _ => e⟩
  obtain ⟨i,hi⟩ := pos
  exact ⟨i,hi,fun j hj e => (some ⟨j,hj,e⟩).elim⟩
end EFL13M33Three.Outside.Regular.Leaf
