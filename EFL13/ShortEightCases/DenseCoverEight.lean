module
public import EFL13.ShortEightCases.PackedCompleteEight
@[expose] public section
namespace EFLShortEight
open Finset

theorem coverEdgeCount {E : Edges} {C : Blocks} (ex : ExactCover E C) :
    E.card = ∑ B ∈ C, B.card.choose 2 := by
  rw [← ex.spanning,card_biUnion ex.separate]
  simp only [blockEdges,card_powersetCard]

theorem totalSlots (C : Blocks) :
    (∑ i : Label, slots C i) = ∑ B ∈ C, B.card := by
  simp only [slots,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

theorem twentyFive_saturation {E : Edges} {C : Blocks} (ex : ExactCover E C)
    (e25 : E.card = 25) (cap : ∀ i, slots C i ≤ 4) (cost : (∑ B ∈ C, excess B) ≤ 6) :
    (∀ i, slots C i = 4) ∧ (∀ B ∈ C, B.card = 2 ∨ B.card = 3) ∧
      (largeBlocks C).card = 6 := by
  have capTotal : (∑ B ∈ C, B.card) ≤ 32 := by
    have e := sum_le_sum (s := (univ : Finset Label)) (g := fun _ => 4) (fun i _ => cap i)
    rw [totalSlots,sum_const] at e
    exact e
  have local_bound (B : Block) (b : B ∈ C) : 2 * B.card.choose 2 ≤ B.card + 3 * excess B := by
    obtain ⟨lo,hi⟩ := ex.sizes B b
    unfold excess
    interval_cases B.card <;> decide
  have t := sum_le_sum local_bound
  rw [← mul_sum,← coverEdgeCount ex,e25,sum_add_distrib,← mul_sum] at t
  have t32 : (∑ B ∈ C, B.card) = 32 := by omega
  have c6 : (∑ B ∈ C, excess B) = 6 := by omega
  have eqSlots : (∑ i : Label, slots C i) = ∑ _i : Label, 4 := by
    rw [totalSlots,t32,sum_const]
    decide
  have tight : (∑ B ∈ C, 2 * B.card.choose 2) = ∑ B ∈ C, (B.card + 3 * excess B) := by
    rw [← mul_sum,← coverEdgeCount ex,e25,sum_add_distrib,← mul_sum,t32,c6]
    decide
  have atMostThree (B : Block) (b : B ∈ C) : B.card = 2 ∨ B.card = 3 := by
    have e := (sum_eq_sum_iff_of_le local_bound).mp tight B b
    obtain ⟨lo,hi⟩ := ex.sizes B b
    unfold excess at e
    interval_cases B.card <;> first | decide | exact absurd e (by decide)
  refine ⟨fun i => (sum_eq_sum_iff_of_le (fun i _ => cap i)).mp eqSlots i (mem_univ i),
    atMostThree,?_⟩
  have e : (∑ B ∈ C, excess B) = ∑ B ∈ C, (if 3 ≤ B.card then 1 else 0) := by
    apply sum_congr rfl
    intro B hB
    rcases atMostThree B hB with c | c <;> simp [excess,c]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,c6] at e
  exact e.symm

def incident (E : Edges) (i : Label) : Edges := E.filter (i ∈ ·)

private theorem localBlockDegree (B : Block) (i : Label) :
    (incident (blockEdges B) i).card = if i ∈ B then B.card - 1 else 0 := by
  by_cases h : i ∈ B
  · have eq : incident (blockEdges B) i = (B.erase i).image (fun j => ({i,j} : Block)) := by
      ext e
      constructor
      · intro m
        obtain ⟨q,ie⟩ := mem_filter.mp m
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp q
        obtain ⟨j,hj⟩ := card_eq_one.mp (show (e.erase i).card = 1 by rw [card_erase_of_mem ie,sz])
        have m' : j ∈ e.erase i := hj ▸ mem_singleton_self j
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne_of_mem_erase m',sub (mem_of_mem_erase m')⟩,
          by rw [← insert_erase ie,hj]⟩
      · intro m
        obtain ⟨j,hj,rfl⟩ := mem_image.mp m
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset h (singleton_subset_iff.mpr (mem_of_mem_erase hj)),
            card_pair (ne_of_mem_erase hj).symm⟩,mem_insert_self _ _⟩
    rw [eq,card_image_of_injOn,card_erase_of_mem h,ite_eq_left h]
    intro a ha b hb eqab
    have na := ne_of_mem_erase ha
    change ({i,a} : Block) = {i,b} at eqab
    have same : a ∈ ({i,b} : Block) := eqab ▸ mem_insert_of_mem (mem_singleton_self a)
    exact (mem_insert.mp same).resolve_left na |> mem_singleton.mp
  · have emp : incident (blockEdges B) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨m,hi⟩ := mem_filter.mp he
      exact h ((mem_powersetCard.mp m).1 hi)
    simp [emp,h]

theorem incidentCover {E : Edges} {C : Blocks} (ex : ExactCover E C) (i : Label) :
    (incident E i).card = ∑ B ∈ C, (if i ∈ B then B.card - 1 else 0) := by
  have eq : incident E i = C.biUnion (fun B => incident (blockEdges B) i) := by
    rw [← ex.spanning]
    ext e
    simp only [incident,mem_filter,mem_biUnion]
    exact ⟨fun ⟨⟨B,hB,he⟩,ie⟩ => ⟨B,hB,he,ie⟩,
      fun ⟨B,hB,he,ie⟩ => ⟨⟨B,hB,he⟩,ie⟩⟩
  have d : (↑C : Set Block).PairwiseDisjoint (fun B => incident (blockEdges B) i) :=
    fun B b A a ne => (ex.separate b a ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_biUnion d]
  exact sum_congr rfl fun B _ => localBlockDegree B i

theorem largeCover {E : Edges} {C : Blocks} (ex : ExactCover E C) :
    ExactCover ((largeBlocks C).biUnion blockEdges) (largeBlocks C) where
  spanning := rfl
  separate := fun _A a _B b ne => ex.separate (mem_filter.mp a).1 (mem_filter.mp b).1 ne
  sizes := fun B b => ex.sizes B (mem_filter.mp b).1

theorem smallLargeDegrees {E : Edges} {C : Blocks} (ex : ExactCover E C)
    (rank : ∀ B ∈ C, B.card = 2 ∨ B.card = 3) (i : Label) :
    (incident E i).card = slots C i + slots (largeBlocks C) i ∧
      (incident ((largeBlocks C).biUnion blockEdges) i).card = 2 * slots (largeBlocks C) i := by
  have slotsSum (D : Blocks) : slots D i = ∑ B ∈ D, (if i ∈ B then 1 else 0) := by
    exact card_filter _ _
  have extra : slots (largeBlocks C) i =
      ∑ B ∈ C, (if i ∈ B ∧ 3 ≤ B.card then 1 else 0) := by
    simp only [slots,largeBlocks,filter_filter,card_filter,and_comm]
  constructor
  · rw [incidentCover ex i,slotsSum,extra,← sum_add_distrib]
    apply sum_congr rfl
    intro B b
    rcases rank B b with h | h <;> by_cases q : i ∈ B <;> simp [h,q]
  · rw [incidentCover (largeCover ex) i,slotsSum,mul_sum]
    apply sum_congr rfl
    intro B b
    obtain ⟨bc,hc⟩ := mem_filter.mp b
    have eq : B.card = 3 := (rank B bc).resolve_left (by omega)
    by_cases q : i ∈ B <;> simp [eq,q]

end EFLShortEight
