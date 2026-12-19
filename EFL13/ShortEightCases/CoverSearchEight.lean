module
public import EFL13.ShortEightCases.DualEight
@[expose] public section

namespace EFLShortEight
open Finset

/-- All feasible covers must pass `leaf`. The branch order and candidate index
can be supplied by any implementation with the indicated coverage properties. -/
def checkCovers (pick : Edges → Option Block) (candidates : Block → List Block)
    (leaf : Blocks → Bool) : Nat → Edges → (Label → Nat) → Nat → Blocks → Bool
  | 0, E, _, _, done => if E = ∅ then leaf done else false
  | n+1, E, cap, room, done =>
    match pick E with
    | none => leaf done
    | some e => (candidates e).all fun B =>
        if blockEdges B ⊆ E ∧ excess B ≤ room ∧ (∀ i ∈ B, 0 < cap i)
        then checkCovers pick candidates leaf n (E \ blockEdges B)
          (fun i => cap i - if i ∈ B then 1 else 0) (room - excess B) (insert B done)
        else true

private theorem cover_empty {E : Edges} {C : Blocks} (ex : ExactCover E C)
    (h : E = ∅) : C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro B b
  obtain ⟨e,sub,cp⟩ := exists_subset_card_eq (ex.sizes B b).1
  have he : e ∈ E := ex.spanning ▸ mem_biUnion.mpr ⟨B,b,mem_powersetCard.mpr ⟨sub,cp⟩⟩
  simp [h] at he

private theorem cover_remove {E : Edges} {C : Blocks} (ex : ExactCover E C)
    {B : Block} (b : B ∈ C) : ExactCover (E \ blockEdges B) (C.erase B) := by
  constructor
  · ext e
    constructor
    · intro he
      obtain ⟨A,a,ea⟩ := mem_biUnion.mp he
      obtain ⟨ne,aC⟩ := mem_erase.mp a
      have m : e ∈ E := ex.spanning ▸ mem_biUnion.mpr ⟨A,aC,ea⟩
      exact mem_sdiff.mpr ⟨m,fun hb => disjoint_left.mp (ex.separate aC b ne) ea hb⟩
    · intro he
      obtain ⟨m,nb⟩ := mem_sdiff.mp he
      obtain ⟨A,a,ea⟩ := mem_biUnion.mp (ex.spanning.symm ▸ m)
      have ne : A ≠ B := fun eq => nb (eq ▸ ea)
      exact mem_biUnion.mpr ⟨A,mem_erase.mpr ⟨ne,a⟩,ea⟩
  · intro A a D d ne
    exact ex.separate (mem_of_mem_erase a) (mem_of_mem_erase d) ne
  · exact fun A a => ex.sizes A (mem_of_mem_erase a)

theorem checkCovers_complete (pick : Edges → Option Block)
    (candidates : Block → List Block) (leaf : Blocks → Bool)
    (none_empty : ∀ E C, ExactCover E C → pick E = none → E = ∅)
    (picked : ∀ E e, pick E = some e → e ∈ E)
    (indexed : ∀ e B, e ∈ blockEdges B → 2 ≤ B.card → B.card ≤ 4 → B ∈ candidates e)
    (fuel : Nat) :
    ∀ (E : Edges) (C : Blocks) (cap : Label → Nat) (room : Nat) (done : Blocks),
      E.card ≤ fuel → ExactCover E C → (∀ i, slots C i ≤ cap i) →
      (∑ B ∈ C, excess B) ≤ room →
      checkCovers pick candidates leaf fuel E cap room done = true →
      leaf (C ∪ done) = true := by
  induction fuel with
  | zero =>
    intro E C cap room done ef ex sc rc check
    have empty : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ef)
    have ce := cover_empty ex empty
    simpa [checkCovers,empty,ce] using check
  | succ n ih =>
    intro E C cap room done ef ex sc rc check
    cases h : pick E with
    | none =>
      have ce := cover_empty ex (none_empty E C ex h)
      simpa [checkCovers,h,ce] using check
    | some e =>
      have he := picked E e h
      obtain ⟨B,b,eb⟩ := mem_biUnion.mp (ex.spanning.symm ▸ he)
      obtain ⟨lo,hi⟩ := ex.sizes B b
      have ib := indexed e B eb lo hi
      have sub : blockEdges B ⊆ E := by
        intro z hz
        exact ex.spanning ▸ mem_biUnion.mpr ⟨B,b,hz⟩
      have fuel' : (E \ blockEdges B).card ≤ n := by
        rw [card_sdiff_of_subset sub]
        have ec := card_pos.mpr ⟨e,eb⟩
        omega
      have cost := sum_erase_add C excess b
      have room' : (∑ A ∈ C.erase B, excess A) ≤ room - excess B := by omega
      have pos (i : Label) (hi : i ∈ B) : 0 < cap i :=
        (card_pos.mpr ⟨B,mem_filter.mpr ⟨b,hi⟩⟩).trans_le (sc i)
      have sc' (i : Label) : slots (C.erase B) i ≤ cap i - if i ∈ B then 1 else 0 := by
        by_cases hi : i ∈ B
        · have eq : (C.erase B).filter (i ∈ ·) = (C.filter (i ∈ ·)).erase B := by
            ext A
            simp only [mem_filter,mem_erase]
            tauto
          have b' : B ∈ C.filter (i ∈ ·) := mem_filter.mpr ⟨b,hi⟩
          simpa only [slots,eq,hi,ite_true,card_erase_of_mem b'] using
            (Nat.sub_le_sub_right (sc i) 1)
        · simp only [hi,ite_false,Nat.sub_zero]
          exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (sc i)
      simp only [checkCovers,h] at check
      have child := List.all_eq_true.mp check B ib
      have child' : checkCovers pick candidates leaf n (E \ blockEdges B)
          (fun i => cap i - if i ∈ B then 1 else 0) (room - excess B) (insert B done) = true := by
        rw [ite_eq_left ⟨sub,by omega,pos⟩] at child
        exact child
      have e := ih _ _ _ _ _ fuel' (cover_remove ex b) sc' room' child'
      have merge : C.erase B ∪ insert B done = C ∪ done := by
        ext A
        simp only [mem_union,mem_erase,mem_insert]
        by_cases eq : A = B
        · simp [eq,b]
        · simp [eq]
      simpa only [merge] using e

end EFLShortEight
