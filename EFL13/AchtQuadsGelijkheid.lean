module
public import EFL13.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q : Family} {F : Line}

private def outside (F L : Line) := L \ F

private def through (A : Family) (x : Fin 13) := A.filter fun L => x ∈ L

private def quads (Q : Family) := Q.filter fun L => L.card = 4

private theorem exterior_pieces_disjoint (linear : Linear Q)
    {A : Family} (hA : A ⊆ Q) {x : Fin 13} :
    (through A x : Set Line).PairwiseDisjoint (fun L => (outside F L).erase x) := by
  intro L hL M hM hne
  refine disjoint_left.mpr ?_
  intro y hyL hyM
  have yl := mem_erase.mp hyL
  have ym := mem_erase.mp hyM
  have hl := mem_filter.mp (mem_coe.mp hL)
  have hm := mem_filter.mp (mem_coe.mp hM)
  have sub : ({x,y} : Line) ⊆ L ∩ M := insert_subset_iff.mpr
    ⟨mem_inter.mpr ⟨hl.2, hm.2⟩, singleton_subset_iff.mpr
      (mem_inter.mpr ⟨(mem_sdiff.mp yl.2).1, (mem_sdiff.mp ym.2).1⟩)⟩
  have b := card_le_card sub
  rw [card_pair yl.1.symm] at b
  have := linear L (hA hl.1) M (hA hm.1) hne
  omega

private theorem exterior_star (linear : Linear Q) (cF : F.card = 5)
    {A : Family} (hA : A ⊆ Q) {x : Fin 13} (hx : x ∉ F) :
    ∑ L ∈ through A x, ((outside F L).erase x).card ≤ 7 := by
  let S := through A x
  let B : Line := univ \ F
  let others (L : Line) := (outside F L).erase x
  have bx : x ∈ B := mem_sdiff.mpr ⟨mem_univ _, hx⟩
  have bc : B.card = 8 := by
    rw [show B = univ \ F from rfl, card_sdiff_of_subset (subset_univ F), cF]
    decide
  have apart := exterior_pieces_disjoint (F := F) (x := x) linear hA
  have subset : S.biUnion others ⊆ B.erase x := by
    intro y hy
    obtain ⟨L, _, hyL⟩ := mem_biUnion.mp hy
    obtain ⟨hne, hyL⟩ := mem_erase.mp hyL
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hyL).2⟩⟩
  have hb := card_le_card subset
  rw [card_biUnion apart, card_erase_of_mem bx, bc] at hb
  exact hb

private theorem quad_exterior (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    {L : Line} (hL : L ∈ quads Q) : 3 ≤ (outside F L).card := by
  obtain ⟨hl, hc⟩ := mem_filter.mp hL
  have hne : L ≠ F := fun he => by rw [he, cF] at hc; contradiction
  have hi := linear L hl F hF hne
  have hs := card_sdiff_add_card_inter L F
  change 3 ≤ (L \ F).card
  omega

private theorem incident (A : Family) (F : Line) :
    (∑ L ∈ A, (outside F L).card) = ∑ x ∈ ((univ : Line) \ F), (through A x).card := by
  have e (L : Line) : outside F L = ((univ : Line) \ F).filter (fun x => x ∈ L) := by
    ext x
    simp [outside, and_comm]
  simp only [e, through, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

private theorem quad_star_lower (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    {x : Fin 13} (hx : x ∉ F) :
    2 * (through (quads Q) x).card ≤
      ∑ L ∈ through (quads Q) x, ((outside F L).erase x).card := by
  have lo (L : Line) (hL : L ∈ through (quads Q) x) :
      2 ≤ ((outside F L).erase x).card := by
    obtain ⟨hquad, hxL⟩ := mem_filter.mp hL
    have h3 := quad_exterior linear hF cF hquad
    rw [card_erase_of_mem (show x ∈ outside F L from mem_sdiff.mpr ⟨hxL, hx⟩)]
    omega
  have bound := sum_le_sum lo
  simpa [sum_const, nsmul_eq_mul, mul_comm 2] using bound

private theorem equality (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    (q8 : count Q 4 = 8) :
    (∀ x ∉ F, (through (quads Q) x).card = 3) ∧
    (∀ L ∈ quads Q, (outside F L).card = 3) := by
  let B : Line := univ \ F
  have bc : B.card = 8 := by
    rw [show B = univ \ F from rfl, card_sdiff_of_subset (subset_univ F), cF]
    decide
  have le3 (x : Fin 13) (hx : x ∈ B) : (through (quads Q) x).card ≤ 3 := by
    have hne := (mem_sdiff.mp hx).2
    have h1 := quad_star_lower linear hF cF hne
    have h2 := exterior_star linear cF (A := quads Q) (filter_subset _ _) hne
    omega
  have lo := sum_le_sum (fun L hL => quad_exterior linear hF cF (L := L) hL)
  have hi := sum_le_sum le3
  have qcard : (quads Q).card = 8 := q8
  rw [sum_const, qcard] at lo
  rw [sum_const, bc] at hi
  change 24 ≤ ∑ L ∈ quads Q, (outside F L).card at lo
  change (∑ x ∈ B, (through (quads Q) x).card) ≤ 24 at hi
  have same := incident (quads Q) F
  change (∑ L ∈ quads Q, (outside F L).card) = ∑ x ∈ B, (through (quads Q) x).card at same
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxB : x ∈ B := mem_sdiff.mpr ⟨mem_univ _, hx⟩
    have sumErase : ∑ y ∈ B.erase x, (through (quads Q) y).card ≤ ∑ _y ∈ B.erase x, 3 :=
      sum_le_sum (fun y hy => le3 y (mem_erase.mp hy).2)
    rw [sum_const, card_erase_of_mem hxB, bc] at sumErase
    change (∑ y ∈ B.erase x, (through (quads Q) y).card) ≤ 21 at sumErase
    have e := sum_erase_add B (fun y => (through (quads Q) y).card) hxB
    have := le3 x hxB
    omega
  · intro L hL
    have lowerErase : (∑ _K ∈ (quads Q).erase L, 3) ≤
        ∑ K ∈ (quads Q).erase L, (outside F K).card :=
      sum_le_sum (fun K hK => quad_exterior linear hF cF (mem_erase.mp hK).2)
    rw [sum_const, card_erase_of_mem hL, qcard] at lowerErase
    change 21 ≤ ∑ K ∈ (quads Q).erase L, (outside F K).card at lowerErase
    have e := sum_erase_add (quads Q) (fun K => (outside F K).card) hL
    have := quad_exterior linear hF cF hL
    omega

/-- Equality forces each exterior point onto three quads and each quad onto
exactly three exterior points. -/
theorem eight_quads_exterior_equality (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    (q8 : count Q 4 = 8) :
    (∀ x ∉ F, (Q.filter (fun L => L.card = 4 ∧ x ∈ L)).card = 3) ∧
    (∀ L ∈ Q, L.card = 4 → (L \ F).card = 3) := by
  obtain ⟨hp, hl⟩ := equality linear hF cF q8
  exact ⟨fun x hx => by simpa [through, quads, filter_filter] using hp x hx,
    fun L hL hc => hl L (mem_filter.mpr ⟨hL, hc⟩)⟩

private theorem exterior_nonquad_budget (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    (q8 : count Q 4 = 8) {S : Family} (hS : S ⊆ Q)
    (apart : Disjoint S (quads Q)) {x : Fin 13} (hx : x ∉ F) :
    ∑ L ∈ through S x, ((outside F L).erase x).card ≤ 1 := by
  have sub : S ∪ quads Q ⊆ Q := union_subset hS (filter_subset _ _)
  have sup := exterior_star linear cF sub hx
  have low := quad_star_lower linear hF cF hx
  have countx := (equality linear hF cF q8).1 x hx
  have e : through (S ∪ quads Q) x = through S x ∪ through (quads Q) x := by
    ext L
    simp [through, or_and_right]
  have dis : Disjoint (through S x) (through (quads Q) x) :=
    apart.mono (filter_subset _ _) (filter_subset _ _)
  rw [e, sum_union dis] at sup
  omega

theorem eight_quads_exterior_line_is_pair (linear : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (hF : F ∈ Q) (cF : F.card = 5) (q8 : count Q 4 = 8)
    {L : Line} (hL : L ∈ Q) (dL : Disjoint L F) : L.card = 2 := by
  have unchanged : outside F L = L := sdiff_eq_left.mpr dL
  have notquad : L ∉ quads Q := by
    intro hq
    have hc := (equality linear hF cF q8).2 L hq
    rw [unchanged, (mem_filter.mp hq).2] at hc
    contradiction
  have lo := size L hL
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by omega)
  have xF : x ∉ F := fun hxF => disjoint_left.mp dL hx hxF
  have b := exterior_nonquad_budget linear hF cF q8 (S := {L})
    (singleton_subset_iff.mpr hL) (by simpa using notquad) xF
  have e : through {L} x = {L} := by simp [through, hx]
  rw [e, sum_singleton, unchanged, card_erase_of_mem hx] at b
  omega

/-- Two distinct lines outside the five-point anchor cannot share a point. -/
theorem eight_quads_exterior_disjoint (linear : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (hF : F ∈ Q) (cF : F.card = 5) (q8 : count Q 4 = 8)
    {L M : Line} (hL : L ∈ Q) (hM : M ∈ Q)
    (dL : Disjoint L F) (dM : Disjoint M F) (hne : L ≠ M) : Disjoint L M := by
  refine disjoint_left.mpr ?_
  intro x hxL hxM
  have lx := eight_quads_exterior_line_is_pair linear size hF cF q8 hL dL
  have mx := eight_quads_exterior_line_is_pair linear size hF cF q8 hM dM
  have hxF : x ∉ F := fun hx => disjoint_left.mp dL hxL hx
  have sub : ({L,M} : Family) ⊆ Q :=
    insert_subset_iff.mpr ⟨hL, singleton_subset_iff.mpr hM⟩
  have apart : Disjoint ({L,M} : Family) (quads Q) := by
    rw [disjoint_left]
    intro K hK
    simp only [mem_insert, mem_singleton] at hK
    rcases hK with rfl | rfl <;> simp [quads, lx, mx]
  have b := exterior_nonquad_budget linear hF cF q8 sub apart hxF
  have e : through {L,M} x = {L,M} := by simp [through, hxL, hxM]
  rw [e, sum_insert (by simpa using hne), sum_singleton,
    show outside F L = L from sdiff_eq_left.mpr dL,
    show outside F M = M from sdiff_eq_left.mpr dM,
    card_erase_of_mem hxL, card_erase_of_mem hxM, lx, mx] at b
  contradiction

private theorem exterior_pair_capacity (linear : Linear Q) (cF : F.card = 5) :
    ∑ L ∈ Q, (outside F L).card.choose 2 ≤ 28 := by
  let pairs (L : Line) := (outside F L).powersetCard 2
  have apart : (Q : Set Line).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨hl, hs⟩ := mem_powersetCard.mp hp
    have hm := (mem_powersetCard.mp hq).1
    have bound := card_le_card (show p ⊆ L ∩ M from fun x hx =>
      mem_inter.mpr ⟨(mem_sdiff.mp (hl hx)).1, (mem_sdiff.mp (hm hx)).1⟩)
    have small := linear L hL M hM hne
    omega
  have sub : Q.biUnion pairs ⊆ ((univ : Line) \ F).powersetCard 2 := by
    intro p hp
    obtain ⟨L, _, hL⟩ := mem_biUnion.mp hp
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hL
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨mem_univ _, (mem_sdiff.mp (hsub hx)).2⟩, hcard⟩
  have bound := card_le_card sub
  rw [card_biUnion apart, card_powersetCard, card_sdiff_of_subset (subset_univ F), cF] at bound
  simpa only [pairs, card_powersetCard, show (13 - 5 : Nat).choose 2 = 28 by decide,
    card_univ, Fintype.card_fin] using bound

/-- At most four triples fit in the exterior pairs left by the eight quads. -/
theorem eight_quads_at_most_four_triples (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    (q8 : count Q 4 = 8) : count Q 3 ≤ 4 := by
  have term (L : Line) (hL : L ∈ Q) :
      (if L.card = 3 then 1 else 0) + (if L.card = 4 then 3 else 0) ≤
        (outside F L).card.choose 2 := by
    by_cases h3 : L.card = 3
    · have hne : L ≠ F := fun he => by rw [he, cF] at h3; contradiction
      have small := linear L hL F hF hne
      have hs := card_sdiff_add_card_inter L F
      have lb : 2 ≤ (outside F L).card := by
        change 2 ≤ (L \ F).card
        omega
      simpa [h3] using (Nat.choose_le_choose 2 lb : (2 : Nat).choose 2 ≤ _)
    · by_cases h4 : L.card = 4
      · have lb := quad_exterior linear hF cF (mem_filter.mpr ⟨hL, h4⟩)
        simpa [h3, h4] using (Nat.choose_le_choose 2 lb : (3 : Nat).choose 2 ≤ _)
      · simp [h3, h4]
  have lo := sum_le_sum term
  have hi := exterior_pair_capacity linear cF
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at lo
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one] at lo
  change count Q 3 + count Q 4 * 3 ≤ _ at lo
  omega

/-- The non-pair lines meeting the anchor, apart from the anchor itself,
fit into twelve different colours. -/
theorem eight_quads_anchored_nonpairs (linear : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (hF : F ∈ Q) (cF : F.card = 5) (f1 : count Q 5 = 1) (q8 : count Q 4 = 8) :
    ((Q.erase F).filter fun L => 3 ≤ L.card ∧ ¬ Disjoint L F).card ≤ 12 := by
  obtain ⟨K, hK⟩ := card_eq_one.mp f1
  have he : F = K := by
    have h : F ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hF, cF⟩
    rwa [hK, mem_singleton] at h
  have sub : ((Q.erase F).filter fun L => 3 ≤ L.card ∧ ¬ Disjoint L F) ⊆
      (Q.filter fun L => L.card = 3) ∪ quads Q := by
    intro L hL
    obtain ⟨hL', h3, _⟩ := mem_filter.mp hL
    obtain ⟨hne, hQ⟩ := mem_erase.mp hL'
    have h5 (h : L.card = 5) : False := by
      have h' : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ, h⟩
      rw [hK, mem_singleton] at h'
      exact hne (h'.trans he.symm)
    have hlim := cap L hQ
    have e : L.card = 3 ∨ L.card = 4 := by
      by_cases hh : L.card = 5
      · exact (h5 hh).elim
      · omega
    exact mem_union.mpr (e.imp (fun h => mem_filter.mpr ⟨hQ, h⟩)
      (fun h => mem_filter.mpr ⟨hQ, h⟩))
  have b := (card_le_card sub).trans
    (card_union_le (Q.filter (fun L => L.card = 3)) (quads Q))
  have ht := eight_quads_at_most_four_triples linear hF cF q8
  change _ ≤ count Q 3 + count Q 4 at b
  omega

/-- The outside pairs missed by the quads form a matching covering every
outside point. The relation expressed here is symmetric in its two points. -/
theorem eight_quads_unique_unused_neighbour (linear : Linear Q) (hF : F ∈ Q) (cF : F.card = 5)
    (q8 : count Q 4 = 8) {x : Fin 13} (hx : x ∉ F) :
    ∃! y, y ∉ F ∧ y ≠ x ∧ ∀ L ∈ Q, L.card = 4 → x ∈ L → y ∉ L := by
  let S := through (quads Q) x
  let others (L : Line) := (outside F L).erase x
  let used := S.biUnion others
  let pot : Line := (univ \ F).erase x
  have pot_card : pot.card = 7 := by
    rw [show pot = ((univ : Line) \ F).erase x from rfl,
      card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hx⟩),
      card_sdiff_of_subset (subset_univ F), cF]
    decide
  have used_sub : used ⊆ pot := by
    intro y hy
    obtain ⟨L, _, hyL⟩ := mem_biUnion.mp hy
    obtain ⟨hne, hyL⟩ := mem_erase.mp hyL
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hyL).2⟩⟩
  have used_card : used.card = 6 := by
    have d := exterior_pieces_disjoint (F := F) (x := x) (A := quads Q) linear (filter_subset _ _)
    change (S.biUnion others).card = 6
    rw [card_biUnion d]
    have eq (L : Line) (hL : L ∈ S) : (others L).card = 2 := by
      obtain ⟨hQ, hxL⟩ := mem_filter.mp hL
      have ex := (equality linear hF cF q8).2 L hQ
      change ((outside F L).erase x).card = 2
      rw [card_erase_of_mem (show x ∈ outside F L from mem_sdiff.mpr ⟨hxL, hx⟩), ex]
    rw [sum_congr rfl eq, sum_const, (equality linear hF cF q8).1 x hx]
    rfl
  have lone : (pot \ used).card = 1 := by
    rw [card_sdiff_of_subset used_sub, pot_card, used_card]
  obtain ⟨y, hy⟩ := card_eq_one.mp lone
  have spec (z : Fin 13) :
      z ∈ pot \ used ↔ z ∉ F ∧ z ≠ x ∧ ∀ L ∈ Q, L.card = 4 → x ∈ L → z ∉ L := by
    constructor
    · intro hz
      obtain ⟨hp, hnu⟩ := mem_sdiff.mp hz
      obtain ⟨hne, hnf⟩ := mem_erase.mp hp
      refine ⟨(mem_sdiff.mp hnf).2, hne, ?_⟩
      intro L hL h4 hxL hzL
      exact hnu (mem_biUnion.mpr ⟨L, mem_filter.mpr ⟨mem_filter.mpr ⟨hL, h4⟩, hxL⟩,
        mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hzL, (mem_sdiff.mp hnf).2⟩⟩⟩)
    · rintro ⟨hnF, hnX, h⟩
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnX, mem_sdiff.mpr ⟨mem_univ _, hnF⟩⟩, ?_⟩
      intro hu
      obtain ⟨L, hS, hO⟩ := mem_biUnion.mp hu
      obtain ⟨hQ, hxL⟩ := mem_filter.mp hS
      obtain ⟨hL, h4⟩ := mem_filter.mp hQ
      exact h L hL h4 hxL (mem_sdiff.mp (mem_erase.mp hO).2).1
  refine ⟨y, (spec y).mp (hy ▸ mem_singleton_self y), fun z hz => ?_⟩
  simpa only [hy, mem_singleton] using (spec z).mpr hz


end EFL13Geometry
