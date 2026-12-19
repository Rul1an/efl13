module
public import EFL13.ShortEight
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLShortQuadNine

abbrev Label := Fin 8
abbrev Block := Finset Label
abbrev Blocks := Finset Block
abbrev Edges := Finset Block

def dualBlock {Q : Family} (label : Label ≃ ↥(quads Q)) (x : Fin 13) : Block :=
  univ.filter (fun i => x ∈ (label i).val)

def blockEdges (B : Block) : Edges := B.powersetCard 2

def openEdges {Q : Family} (label : Label ≃ ↥(quads Q)) : Edges :=
  ((univ : Block).powersetCard 2).filter
    (fun p => ∃ x : Fin 13, p ⊆ dualBlock label x)

def dualBlocks {Q : Family} (label : Label ≃ ↥(quads Q)) : Blocks :=
  (univ.image (dualBlock label)).filter (fun B => 2 ≤ B.card)

def slots (C : Blocks) (i : Label) : Nat := (C.filter (i ∈ ·)).card

def excess (B : Block) : Nat := B.card.choose 2 - (B.card - 1)

structure ExactCover (E : Edges) (C : Blocks) : Prop where
  spanning : C.biUnion blockEdges = E
  separate : (↑C : Set Block).PairwiseDisjoint blockEdges
  sizes : ∀ B ∈ C, 2 ≤ B.card ∧ B.card ≤ 4

@[simp] theorem mem_dualBlock {Q : Family} {label : Label ≃ ↥(quads Q)}
    {x : Fin 13} {i : Label} : i ∈ dualBlock label x ↔ x ∈ (label i).val := by
  simp [dualBlock]

theorem dualBlock_card {Q : Family} (label : Label ≃ ↥(quads Q)) (x : Fin 13) :
    (dualBlock label x).card = degree Q x := by
  have e : (dualBlock label x).image (fun i => (label i).val) = star (quads Q) x := by
    ext L
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨(label i).property,mem_dualBlock.mp hi⟩
    · intro m
      obtain ⟨hq,hx⟩ := mem_filter.mp m
      let i := label.symm ⟨L,hq⟩
      have h : (label i).val = L := congrArg Subtype.val (label.apply_symm_apply ⟨L,hq⟩)
      exact mem_image.mpr ⟨i,mem_dualBlock.mpr (h.symm ▸ hx),h⟩
  rw [← show (star (quads Q) x).card = degree Q x from rfl,← e]
  exact (card_image_of_injective _ fun _ _ h => label.injective (Subtype.ext h)).symm

theorem dual_block_pair_unique {Q : Family} (lin : Linear Q)
    (label : Label ≃ ↥(quads Q)) {x y : Fin 13} {p : Block}
    (cp : p.card = 2) (px : p ⊆ dualBlock label x) (py : p ⊆ dualBlock label y) :
    x = y := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp cp
  have ix := mem_dualBlock.mp (px (mem_insert_self _ _))
  have jx := mem_dualBlock.mp (px (mem_insert_of_mem (mem_singleton_self _)))
  have iy := mem_dualBlock.mp (py (mem_insert_self _ _))
  have jy := mem_dualBlock.mp (py (mem_insert_of_mem (mem_singleton_self _)))
  have iQ := (mem_filter.mp (label i).property).1
  have jQ := (mem_filter.mp (label j).property).1
  have nL : (label i).val ≠ (label j).val := fun e => ne (label.injective (Subtype.ext e))
  have d := lin _ iQ _ jQ nL
  by_contra n
  have s : ({x,y} : Line) ⊆ (label i).val ∩ (label j).val :=
    insert_subset (mem_inter.mpr ⟨ix,jx⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨iy,jy⟩))
  have b := card_le_card s
  rw [card_pair n] at b
  omega

theorem geometric_exact_cover {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (label : Label ≃ ↥(quads Q)) :
    ExactCover (openEdges label) (dualBlocks label) ∧
      ∀ i, slots (dualBlocks label) i ≤ 4 := by
  have g : EFLLeeg15.Lineair Q := ⟨fun L l => by rcases rk L l with h | h | h <;> omega,lin,cover⟩
  have decode {B : Block} (h : B ∈ dualBlocks label) :
      ∃ x : Fin 13, dualBlock label x = B := by
    obtain ⟨x,_,eq⟩ := mem_image.mp (mem_filter.mp h).1
    exact ⟨x,eq⟩
  constructor
  · constructor
    · ext p
      simp only [mem_biUnion,blockEdges,mem_powersetCard,openEdges,mem_filter,subset_univ,true_and]
      constructor
      · rintro ⟨B,hB,sub,cp⟩
        obtain ⟨x,rfl⟩ := decode hB
        exact ⟨cp,x,sub⟩
      · rintro ⟨cp,x,sub⟩
        exact ⟨dualBlock label x,mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,
          cp ▸ card_le_card sub⟩,sub,cp⟩
    · intro A hA B hB ne
      apply disjoint_left.mpr
      intro p pa pb
      obtain ⟨x,rfl⟩ := decode hA
      obtain ⟨y,rfl⟩ := decode hB
      exact ne (congrArg (dualBlock label) (dual_block_pair_unique lin label
        (mem_powersetCard.mp pa).2 (mem_powersetCard.mp pa).1 (mem_powersetCard.mp pb).1))
    · intro B hB
      obtain ⟨x,rfl⟩ := decode hB
      refine ⟨(mem_filter.mp hB).2,?_⟩
      have e := EFLLeeg15.graadL g x
      change ∑ L ∈ star Q x, (L.card - 1) = 12 at e
      have s : star (quads Q) x ⊆ star Q x :=
        filter_subset_filter _ (filter_subset _ _)
      have b := sum_le_sum_of_subset_of_nonneg s (f := fun L : Line => L.card - 1)
        (fun _ _ _ => Nat.zero_le _)
      have w : (∑ L ∈ star (quads Q) x, (L.card - 1)) =
          ∑ _L ∈ star (quads Q) x, 3 := by
        exact sum_congr rfl fun L m => by rw [(mem_filter.mp (mem_filter.mp m).1).2]
      rw [w,sum_const,nsmul_eq_mul,Nat.cast_id,e] at b
      change degree Q x * 3 ≤ 12 at b
      rw [dualBlock_card]
      omega
  · intro i
    have incl : (dualBlocks label).filter (i ∈ ·) ⊆ (label i).val.image (dualBlock label) := by
      intro B h
      obtain ⟨b,ib⟩ := mem_filter.mp h
      obtain ⟨x,rfl⟩ := decode b
      exact mem_image.mpr ⟨x,mem_dualBlock.mp ib,rfl⟩
    have bound := (card_le_card incl).trans card_image_le
    exact bound.trans (mem_filter.mp (label i).property).2.le

set_option maxHeartbeats 1500000 in
theorem geometric_budget {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cover : Covers Q) (label : Label ≃ ↥(quads Q)) :
    25 ≤ (openEdges label).card ∧
      (∑ B ∈ dualBlocks label, excess B) ≤ (openEdges label).card - 19 := by
  let f := dualBlock label
  let P := (univ : Line).filter (fun x => 2 ≤ (f x).card)
  let C := dualBlocks label
  have ec := (geometric_exact_cover rk lin cover label).1
  have all_inc : (∑ x : Fin 13, (f x).card) = 32 := by
    change (∑ x : Fin 13, (dualBlock label x).card) = 32
    simp only [dualBlock,card_filter]
    rw [sum_comm]
    have r (i : Label) (_ : i ∈ univ) :
        (∑ x : Fin 13, if x ∈ (label i).val then 1 else 0) = 4 := by
      rw [← card_filter,filter_mem_eq_inter,univ_inter]
      exact (mem_filter.mp (label i).property).2
    rw [sum_congr rfl r]
    decide
  have img : P.image f = C := by
    unfold C dualBlocks
    change (univ.filter (fun x : Fin 13 => 2 ≤ #(f x))).image f = (univ.image f).filter (fun B => 2 ≤ #B)
    exact (filter_image (s := (univ : Line)) (f := f) (p := fun B : Block => 2 ≤ B.card)).symm
  have inj : (↑P : Set (Fin 13)).InjOn f := by
    intro x hx y _ eq
    have big := (mem_filter.mp hx).2
    obtain ⟨p,hs,hc⟩ := exists_subset_card_eq big
    change dualBlock label x = dualBlock label y at eq
    exact dual_block_pair_unique lin label hc hs (eq ▸ hs)
  have by_point {g : Nat → Nat} (small : ∀ i < 2, g i = 0) :
      (∑ B ∈ C, g B.card) = ∑ x : Fin 13, g (f x).card := by
    rw [← img,sum_image inj]
    rw [show P = univ.filter (fun x => 2 ≤ (f x).card) from rfl,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : 2 ≤ (f x).card
    · simp [h]
    · simp [h,small _ (by omega : (f x).card < 2)]
  have edge : (openEdges label).card = ∑ x : Fin 13, ((f x).card).choose 2 := by
    rw [← ec.spanning,card_biUnion ec.separate]
    simp only [blockEdges,card_powersetCard]
    exact by_point (g := fun n => n.choose 2) (fun i h => by interval_cases i <;> decide)
  have payload : 19 ≤ ∑ B ∈ C, (B.card - 1) := by
    rw [by_point (g := fun n => n - 1) (fun i h => by omega)]
    have b : ∑ x : Fin 13, (f x).card ≤ ∑ x : Fin 13, ((f x).card - 1 + 1) := by
      exact sum_le_sum fun _ _ => by omega
    rw [all_inc,sum_add_distrib,sum_const] at b
    change 32 ≤ _ + 13 at b
    omega
  have sum_ex :
      (∑ B ∈ C, excess B) + (∑ B ∈ C, (B.card - 1)) = (openEdges label).card := by
    rw [← sum_add_distrib,← ec.spanning,card_biUnion ec.separate]
    refine sum_congr rfl fun B h => ?_
    have a := (ec.sizes B h).1
    have b := (ec.sizes B h).2
    simp only [excess,blockEdges,card_powersetCard]
    interval_cases B.card <;> decide
  have d4 (x : Fin 13) : (f x).card ≤ 4 := by
    by_cases h : 2 ≤ (f x).card
    · exact (ec.sizes (f x) (mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,h⟩)).2
    · omega
  have e25 : 25 ≤ (openEdges label).card := by
    have b : ∑ x : Fin 13, 4 * (f x).card ≤
        ∑ x : Fin 13, (2 * ((f x).card).choose 2 + 6) := by
      apply sum_le_sum
      intro x _
      have h := d4 x
      interval_cases (f x).card <;> decide
    rw [← mul_sum,all_inc,sum_add_distrib,← mul_sum,← edge,sum_const] at b
    change 128 ≤ _ + 78 at b
    omega
  refine ⟨e25,?_⟩
  change (∑ B ∈ C, excess B) ≤ _
  omega

end EFLShortEight
