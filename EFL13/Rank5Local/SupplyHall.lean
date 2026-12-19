module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic
@[expose] public section

namespace EFLSupplyHall
open Finset
variable {A Y I J : Type*} [DecidableEq A] [DecidableEq Y] [Fintype I] [Fintype J]

def multiplicity {X K : Type*} [DecidableEq X] [Fintype K] (location : K → X) (x : X) :=
  ((univ : Finset K).filter (fun k => location k = x)).card

/-- Row tickets claim selected cells, column tickets claim the unselected cells.
Cuts only depend on the sets of anchors and points represented in a Hall subset. -/
theorem select_cells (allowed : Finset (A × Y)) (row : I → A) (block : J → Y)
    (balance : Fintype.card I + Fintype.card J = allowed.card)
    (cut : ∀ a : Finset A, ∀ b : Finset Y,
      ((univ : Finset I).filter (row · ∈ a)).card +
      ((univ : Finset J).filter (block · ∈ b)).card ≤
      (allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b)).card) :
    ∃ D ⊆ allowed,
      (∀ a, (D.filter (fun e => e.1 = a)).card = multiplicity row a) ∧
      (∀ y, (D.filter (fun e => e.2 = y)).card + multiplicity block y =
          (allowed.filter (fun e => e.2 = y)).card) := by
  classical
  let choices : I ⊕ J → Finset (A × Y) := Sum.elim
    (fun i => allowed.filter (fun e => e.1 = row i))
    (fun j => allowed.filter (fun e => e.2 = block j))
  have hall (s : Finset (I ⊕ J)) : s.card ≤ (s.biUnion choices).card := by
    let a := s.toLeft.image row
    let b := s.toRight.image block
    have left : s.toLeft ⊆ univ.filter (row · ∈ a) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem row hi⟩
    have right : s.toRight ⊆ univ.filter (block · ∈ b) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem block hj⟩
    have neighbors : allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b) ⊆ s.biUnion choices := by
      intro e he
      obtain ⟨legal,h⟩ := mem_filter.mp he
      rcases h with ha | hb
      · obtain ⟨i,hi,eq⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,mem_filter.mpr ⟨legal,eq.symm⟩⟩
      · obtain ⟨j,hj,eq⟩ := mem_image.mp hb
        exact mem_biUnion.mpr ⟨.inr j,mem_toRight.mp hj,mem_filter.mpr ⟨legal,eq.symm⟩⟩
    calc
      s.card = s.toLeft.card + s.toRight.card := card_toLeft_add_card_toRight.symm
      _ ≤ _ := Nat.add_le_add (card_le_card left) (card_le_card right)
      _ ≤ _ := cut a b
      _ ≤ _ := card_le_card neighbors
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let l (i : I) := f (.inl i)
  let r (j : J) := f (.inr j)
  have linj : Function.Injective l := fun _ _ h => Sum.inl.inj (inj h)
  have rinj : Function.Injective r := fun _ _ h => Sum.inr.inj (inj h)
  have hl (i : I) : l i ∈ allowed ∧ (l i).1 = row i := mem_filter.mp (mem (.inl i))
  have hr (j : J) : r j ∈ allowed ∧ (r j).2 = block j := mem_filter.mp (mem (.inr j))
  let D := univ.image l
  let N := univ.image r
  have ds : D ⊆ allowed := by
    rintro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact (hl i).1
  have ns : N ⊆ allowed := by
    rintro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he; exact (hr j).1
  have dis : Disjoint D N := by
    apply disjoint_left.mpr
    intro e hd hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨j,_,eq⟩ := mem_image.mp hn
    cases inj eq
  have partition : D ∪ N = allowed := by
    apply eq_of_subset_of_card_le (union_subset ds ns)
    rw [card_union_of_disjoint dis, card_image_of_injective _ linj, card_image_of_injective _ rinj]
    simpa using balance.ge
  refine ⟨D,ds,?_,?_⟩
  · intro a
    simp only [D,filter_image,card_image_of_injective _ linj,multiplicity,(hl _).2]
  · intro y
    have split : Disjoint (D.filter (fun e => e.2 = y)) (N.filter (fun e => e.2 = y)) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    have neg : (N.filter (fun e => e.2 = y)).card = multiplicity block y := by
      simp only [N,filter_image,card_image_of_injective _ rinj,multiplicity,(hr _).2]
    rw [← neg, ← card_union_of_disjoint split, ← filter_union, partition]

end EFLSupplyHall
