module
public import EFL13.M36.HallRow
public import EFL13.MixedPairs.Hubs
@[expose] public section

namespace EFLMixedHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star

def Weight (A : Family) (c : EFL13Geometry.Line → Nat) :=
  ∀ B : Finset Nat, (∑ L ∈ A.filter (fun L => c L ∈ B), L.card) ≤ 6*B.card

private theorem internal_pairs {Q S : Family} (g : EFLLeeg15.Lineair Q) (sub : S ⊆ EFLMixedPairs.bulk Q)
    (U : EFL13Geometry.Line) :
    ∑ L ∈ S, (L ∩ U).card.choose 2 ≤ (U.powersetCard 2 \ P Q).card := by
  let f (L : EFL13Geometry.Line) := (L ∩ U).powersetCard 2
  have dis : (S : Set EFL13Geometry.Line).PairwiseDisjoint f := by
    intro L l M m ne
    apply disjoint_left.mpr
    intro Z zl zm
    obtain ⟨hl,sz⟩ := mem_powersetCard.mp zl
    obtain ⟨hm,_⟩ := mem_powersetCard.mp zm
    have low := card_le_card (subset_inter (hl.trans inter_subset_left) (hm.trans inter_subset_left))
    have high := g.linear L (mem_filter.mp (sub l)).1 M (mem_filter.mp (sub m)).1 ne
    omega
  have inc : S.biUnion f ⊆ U.powersetCard 2 \ P Q := by
    intro Z z
    obtain ⟨L,l,hit⟩ := mem_biUnion.mp z
    obtain ⟨hl,sz⟩ := mem_powersetCard.mp hit
    have lt := mem_filter.mp (sub l)
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hl.trans inter_subset_right,sz⟩,?_⟩
    intro pp
    have ne : Z ≠ L := by rintro rfl; omega
    have high := g.linear Z (mem_filter.mp pp).1 L lt.1 ne
    have low := card_le_card (subset_inter (Subset.rfl : Z ⊆ Z) (hl.trans inter_subset_left))
    omega
  have bound := card_le_card inc
  rw [card_biUnion dis] at bound
  simpa only [f,card_powersetCard] using bound

private theorem incidence_budget {Q S : Family} (g : EFLLeeg15.Lineair Q) (sub : S ⊆ EFLMixedPairs.bulk Q)
    (rk : ∀ L ∈ Q, L.card ≤ 5) (U : EFL13Geometry.Line) {b : Nat} (few : S.card ≤ 2*b) :
    let I := incidences S U
    let A := (U.powersetCard 2 \ P Q).card
    I ≤ A+2*b ∧ 2*I ≤ A+6*b := by
  have local_bounds (L) (l : L ∈ S) :
      let j := (L ∩ U).card
      j ≤ j.choose 2 + 1 ∧ 2*j ≤ j.choose 2 + 3 := by
    let j := (L ∩ U).card
    have d : j ≤ 5 := (card_le_card inter_subset_left).trans (rk _ (mem_filter.mp (sub l)).1)
    change j ≤ j.choose 2 + 1 ∧ 2*j ≤ j.choose 2 + 3
    interval_cases j <;> decide
  have s₂ := sum_le_sum (s := S) (fun L l => (local_bounds L l).1)
  have s₃ := sum_le_sum (s := S) (fun L l => (local_bounds L l).2)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← mul_sum] at s₂ s₃
  have cap := internal_pairs g sub U
  dsimp only [incidences]
  omega

theorem necessary_cuts {Q G : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    {c : EFL13Geometry.Line → Nat} (paired : PairFib (EFLMixedPairs.bulk Q) c)
    (weight : Weight (EFLMixedPairs.bulk Q) c) (gp : PairGraph G) (vc : Valid G c)
    (U : EFL13Geometry.Line) (B : Finset Nat)
    (blocked : ∀ y ∈ U, ∀ k ∈ B, k ∈ atColors (EFLMixedPairs.bulk Q ∪ G) c y) :
    let need := requiredInc G U B.card
    let room := (U.powersetCard 2 \ P Q).card
    need ≤ 6*B.card ∧ need ≤ room+2*B.card ∧ 2*need ≤ room+6*B.card := by
  let S := (EFLMixedPairs.bulk Q).filter (fun L => c L ∈ B)
  have incl : U ×ˢ B ⊆ cells (EFLMixedPairs.bulk Q) c U B ∪ cells G c U B := by
    intro p hp
    obtain ⟨yu,kb⟩ := mem_product.mp hp
    obtain ⟨L,l,eq⟩ := mem_image.mp (blocked _ yu _ kb)
    obtain ⟨l,yl⟩ := mem_thru.mp l
    rcases mem_union.mp l with t | v
    · exact mem_union_left _ (mem_cell.mpr ⟨yu,kb,L,t,yl,eq⟩)
    · exact mem_union_right _ (mem_cell.mpr ⟨yu,kb,L,v,yl,eq⟩)
  have cellcount := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product] at cellcount
  have tr := cells_le_inc (EFLMixedPairs.bulk Q) c U B
  have pr : (cells G c U B).card ≤ pastBudget G U B.card :=
    le_min (cells_le_by_point _ _ _ _) (cells_le_by_neighbour _ gp _ vc _ _)
  have cut := incidence_budget (S := S) g (filter_subset _ _) rk U (short_color_classes paired B)
  have size := weight B
  have sm : incidences S U ≤ ∑ L ∈ S, L.card := sum_le_sum (fun L _ => card_le_card inter_subset_left)
  change incidences S U ≤ _ ∧ 2*incidences S U ≤ _ at cut
  change (cells (EFLMixedPairs.bulk Q) c U B).card ≤ incidences S U at tr
  dsimp only [requiredInc]
  change (∑ L ∈ S, L.card) ≤ 6*B.card at size
  omega

theorem hall_for_subgraph {Q G : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    {c : EFL13Geometry.Line → Nat} (paired : PairFib (EFLMixedPairs.bulk Q) c)
    (weight : Weight (EFLMixedPairs.bulk Q) c) (D : Family) (incl : D ⊆ P Q) (gp : PairGraph G) (vc : Valid G c) (x : Fin 13) (N : EFL13Geometry.Line)
    (gain : Fin 13 → Nat)
    (common : ∀ y ∈ N, gain y ≤ (atColors (EFLMixedPairs.bulk Q ∪ G) c x ∩ atColors (EFLMixedPairs.bulk Q ∪ G) c y).card)
    (cert : ProofRow D G x N gain) :
    ∃ d : N → Nat, Function.Injective d ∧ ∀ y : N, d y ∈ range 13 \ (atColors (EFLMixedPairs.bulk Q ∪ G) c x ∪ atColors (EFLMixedPairs.bulk Q ∪ G) c y.val) := by
  classical
  let F := EFLMixedPairs.bulk Q ∪ G
  let free := range 13 \ atColors F c x
  let allowed (y : N) := range 13 \ (atColors F c x ∪ atColors F c y.val)
  apply (all_card_le_biUnion_card_iff_existsInjective' allowed).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | non
  · simp
  let U := s.image Subtype.val
  have uu : U.card = s.card := card_image_of_injective _ Subtype.val_injective
  have un : U ⊆ N := by intro z hz; obtain ⟨y,_,rfl⟩ := mem_image.mp hz; exact y.property
  have cc := cert U (mem_powerset.mpr un) (non.image _)
  let room := 13-boundDeg D G x
  let b := room+1-U.card
  have easy : U.card ≤ room := cc.1
  have degree (y) : (thru F y).card ≤ boundDeg D G y := by
    have d := EFLMixedPairs.local_budget g y
    change (thru (P Q) y).card + 2*(thru (EFLMixedPairs.bulk Q) y).card ≤ 12 at d
    have eq : thru F y = thru (EFLMixedPairs.bulk Q) y ∪ thru G y := by ext L; simp [F,thru]; tauto
    rw [eq]
    have lim := card_union_le (thru (EFLMixedPairs.bulk Q) y) (thru G y)
    have weak : (thru D y).card ≤ (thru (P Q) y).card :=
      card_le_card (filter_subset_filter _ incl)
    unfold boundDeg tdeg
    omega
  have lo : room ≤ free.card := by
    have cx : (atColors F c x).card ≤ (thru F x).card := card_image_le
    have pr := degree x
    have bb := le_card_sdiff (atColors F c x) (range 13)
    rw [card_range] at bb
    dsimp only [room,free]
    omega
  by_contra! bad
  let missing := free \ s.biUnion allowed
  have enough : b ≤ missing.card := by
    have h := le_card_sdiff (s.biUnion allowed) free
    dsimp only [b,missing]
    omega
  obtain ⟨B,hB,num⟩ := exists_subset_card_eq enough
  have outside : Disjoint B (atColors F c x) := by
    apply disjoint_left.mpr
    intro k kb kx
    exact (mem_sdiff.mp (mem_sdiff.mp (hB kb)).1).2 kx
  have block (y) (yu : y ∈ U) : B ⊆ atColors F c y := by
    intro k kb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp yu
    have h := mem_sdiff.mp (hB kb)
    have f := mem_sdiff.mp h.1
    by_contra miss
    apply h.2
    exact mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨f.1,fun v => (mem_union.mp v).elim f.2 miss⟩⟩
  have bars := necessary_cuts g rk paired weight gp vc U B block
  have nc : (U.powersetCard 2 \ P Q).card ≤ (U.powersetCard 2 \ D).card := card_le_card
    (fun z hz => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun v => (mem_sdiff.mp hz).2 (incl v)⟩)
  rw [num] at bars
  rcases cc.2 with ⟨y,yu,low⟩ | b₁ | b₂ | b₃
  · have p := point_cut outside (block y yu)
    rw [num] at p
    have h := common y (un yu)
    have d := degree y
    change boundDeg D G y < b + gain y at low
    change gain y ≤ (atColors F c x ∩ atColors F c y).card at h
    omega
  · exact (Nat.not_lt_of_ge bars.1) b₁
  · exact (Nat.not_lt_of_ge (bars.2.1.trans (Nat.add_le_add_right nc _))) b₂
  · exact (Nat.not_lt_of_ge (bars.2.2.trans (Nat.add_le_add_right nc _))) b₃
theorem hall_row {Q G : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    {c : EFL13Geometry.Line → Nat} (paired : PairFib (EFLMixedPairs.bulk Q) c)
    (weight : Weight (EFLMixedPairs.bulk Q) c) (gp : PairGraph G) (vc : Valid G c) (x : Fin 13) (N : EFL13Geometry.Line)
    (gain : Fin 13 → Nat)
    (common : ∀ y ∈ N, gain y ≤ (atColors (EFLMixedPairs.bulk Q ∪ G) c x ∩ atColors (EFLMixedPairs.bulk Q ∪ G) c y).card)
    (cert : ProofRow (P Q) G x N gain) :
    ∃ d : N → Nat, Function.Injective d ∧ ∀ y : N, d y ∈ range 13 \ (atColors (EFLMixedPairs.bulk Q ∪ G) c x ∪ atColors (EFLMixedPairs.bulk Q ∪ G) c y.val) :=
  hall_for_subgraph g rk paired weight (P Q) Subset.rfl gp vc x N gain common cert
end EFLMixedHall
