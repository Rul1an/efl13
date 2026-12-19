module
public import EFL13.ShortEightCases.PackedEight
@[expose] public section

namespace EFLShortEight
open Finset

def largeBlocks (C : Blocks) : Blocks := C.filter (fun B => 3 ≤ B.card)

def MoveSound (m : PackedMove) : Prop :=
  m.labels < 2^8 ∧ m.edges < 2^28 ∧
  edgeSet m.edges = blockEdges (labelSet m.labels) ∧ m.cost = excess (labelSet m.labels) ∧
  m.mark = if 3 ≤ (labelSet m.labels).card then 2^m.labels else 0

def TableComplete (table : Array (List PackedMove)) : Prop :=
  ∀ i : Fin 28, ∀ B ∈ indexedBlocks (edgeOf i),
    ∃ m ∈ table[i.val]!, labelSet m.labels = B ∧ MoveSound m

private theorem packed_pick_mem {rem : Nat} {i : Fin 28} (h : packedPick rem = some i) :
    edgeOf i ∈ edgeSet rem :=
  mem_edgeSet_at.mpr (List.find?_some (p := fun j : Fin 28 => rem.testBit j.val) h)

private theorem packed_pick_empty {rem : Nat} (h : packedPick rem = none) :
    edgeSet rem = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have t := (mem_filter.mp hi).2
  have no := List.find?_eq_none.mp h i (List.mem_finRange i)
  simp [t] at no

private theorem exEmpty {E : Edges} {C : Blocks} (ex : ExactCover E C)
    (h : E = ∅) : C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro B b
  obtain ⟨e,sub,cp⟩ := exists_subset_card_eq (ex.sizes B b).1
  have he : e ∈ E := ex.spanning ▸ mem_biUnion.mpr ⟨B,b,mem_powersetCard.mpr ⟨sub,cp⟩⟩
  simp [h] at he

private theorem exRemove {E : Edges} {C : Blocks} (ex : ExactCover E C)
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

def TableCompleteFor (table : Array (List PackedMove)) (allowed : Block → Prop) : Prop :=
  ∀ i : Fin 28, ∀ B ∈ indexedBlocks (edgeOf i), allowed B →
    ∃ m ∈ table[i.val]!, labelSet m.labels = B ∧ MoveSound m

theorem packedCheck_completeFor (table : Array (List PackedMove)) (leaf : Nat → Bool)
    (allowed : Block → Prop) (tc : TableCompleteFor table allowed) (fuel : Nat) :
    ∀ rem C s room done, (edgeSet rem).card ≤ fuel → ExactCover (edgeSet rem) C →
      (∀ B ∈ C, allowed B) → s.valid → (∀ i, slots C i ≤ s.value i) →
      (∑ B ∈ C, excess B) ≤ room →
      packedCheck table leaf fuel rem s room done = true →
      ∃ code, leaf code = true ∧ largeSet code = largeBlocks C ∪ largeSet done := by
  induction fuel with
  | zero =>
    intro rem C s room done f ex permitted valid caps budget check
    by_cases zero : rem = 0
    · have h := exEmpty ex (card_eq_zero.mp (Nat.eq_zero_of_le_zero f))
      exact ⟨done,by simpa [packedCheck,zero] using check,by simp [h,largeBlocks]⟩
    · simp [packedCheck,zero] at check
  | succ n ih =>
    intro rem C s room done f ex permitted valid caps budget check
    cases hp : packedPick rem with
    | none =>
      have h := exEmpty ex (packed_pick_empty hp)
      exact ⟨done,by simpa [packedCheck,hp] using check,by simp [h,largeBlocks]⟩
    | some i =>
      have he := packed_pick_mem hp
      obtain ⟨B,b,eb⟩ := mem_biUnion.mp (ex.spanning.symm ▸ he)
      obtain ⟨bl,bh⟩ := ex.sizes B b
      obtain ⟨m,mt,ml,hlabel,hedge,medges,cost,mk⟩ := tc i B (indexedBlocks_complete eb bl bh) (permitted B b)
      have sub : edgeSet m.edges ⊆ edgeSet rem := by
        rw [medges,ml]
        exact fun e eh => ex.spanning ▸ mem_biUnion.mpr ⟨B,b,eh⟩
      have perm : edgeSet (rem ^^^ m.edges) = edgeSet rem \ blockEdges B := by
        rw [packed_remove sub,medges,ml]
      have fuel' : (edgeSet (rem ^^^ m.edges)).card ≤ n := by
        have bs : blockEdges B ⊆ edgeSet rem := by simpa only [medges,ml] using sub
        rw [perm,card_sdiff_of_subset bs]
        have ec := card_pos.mpr ⟨_,eb⟩
        omega
      have roomcost := sum_erase_add C excess b
      have room' : (∑ A ∈ C.erase B, excess A) ≤ room - m.cost := by
        rw [cost,ml]
        omega
      have positive (j : Label) (hj : j ∈ labelSet m.labels) : 0 < s.value j := by
        rw [ml] at hj
        exact (card_pos.mpr ⟨B,mem_filter.mpr ⟨b,hj⟩⟩).trans_le (caps j)
      have caps' (j : Label) : slots (C.erase B) j ≤ (s.dec m.labels).value j := by
        rw [s.dec_value _ _ valid,ml]
        by_cases hj : j ∈ B
        · have eq : (C.erase B).filter (j ∈ ·) = (C.filter (j ∈ ·)).erase B := by
            ext A
            simp only [mem_filter,mem_erase]
            tauto
          have b' : B ∈ C.filter (j ∈ ·) := mem_filter.mpr ⟨b,hj⟩
          simpa only [slots,eq,hj,ite_true,card_erase_of_mem b'] using
            (Nat.sub_le_sub_right (caps j) 1)
        · simp only [hj,ite_false,Nat.sub_zero]
          exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (caps j)
      simp only [packedCheck,hp] at check
      have child := List.all_eq_true.mp check m mt
      have ok : m.edges &&& rem = m.edges ∧ m.labels &&& s.a1 = m.labels ∧ m.cost ≤ room := by
        refine ⟨packed_subset hedge sub,s.fits _ hlabel valid positive,?_⟩
        rw [cost,ml]
        omega
      rw [ite_eq_left ok] at child
      obtain ⟨k,donek,eqk⟩ := ih _ _ _ _ _ fuel' (perm.symm ▸ exRemove ex b)
        (fun B hB => permitted B (mem_of_mem_erase hB)) (s.dec_valid _ valid) caps' room' child
      refine ⟨k,donek,?_⟩
      rw [eqk,mk,ml]
      by_cases large : 3 ≤ B.card
      · rw [ite_eq_left large,largeSet_insert _ _ hlabel,ml]
        ext A
        simp only [largeBlocks,mem_union,mem_filter,mem_erase,mem_insert]
        by_cases h : A = B
        · simp [h,b,large]
        · simp [h]
      · simp only [large,ite_false,Nat.or_zero]
        ext A
        simp only [largeBlocks,mem_union,mem_filter,mem_erase]
        by_cases h : A = B
        · simp [h,large]
        · simp [h]

theorem packedCheck_complete (table : Array (List PackedMove)) (leaf : Nat → Bool)
    (tc : TableComplete table) (fuel rem : Nat) (C : Blocks) (s : SlotsBits) (room done : Nat)
    (f : (edgeSet rem).card ≤ fuel) (ex : ExactCover (edgeSet rem) C)
    (valid : s.valid) (caps : ∀ i, slots C i ≤ s.value i)
    (budget : (∑ B ∈ C, excess B) ≤ room) (check : packedCheck table leaf fuel rem s room done = true) :
    ∃ code, leaf code = true ∧ largeSet code = largeBlocks C ∪ largeSet done :=
  packedCheck_completeFor table leaf (fun _ => True) (fun i B b _ => tc i B b)
    fuel rem C s room done f ex (fun _ _ => trivial) valid caps budget check

end EFLShortEight
