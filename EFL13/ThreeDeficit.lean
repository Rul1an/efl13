module
public import EFL13.TopBand
@[expose] public section

namespace EFLPairs.Exact13
open Finset
open EFL13Geometry (Linear Covers count)

/-- Colouring obligation for exactly three triples and otherwise only pairs. -/
def ThreeTripleInput : Prop :=
  ∀ (F : Family 13) (A B C : Line 13), (∀ L ∈ F, 2 ≤ L.card) → Linear F →
    A ∈ F → B ∈ F → C ∈ F → A ≠ B → A ≠ C → B ≠ C →
    A.card = 3 → B.card = 3 → C.card = 3 →
    (∀ L ∈ F, 3 ≤ L.card → L = A ∨ L = B ∨ L = C) → ∃ c, Proper F c

/-- t triples, q quadruples, p quintuples; all other lines are pairs. -/
def Shape (F : Family 13) (t q p : ℕ) : Prop :=
  count F 3 = t ∧ count F 4 = q ∧ count F 5 = p ∧ ∀ L ∈ F, 2 ≤ L.card ∧ L.card ≤ 5

/-- A colouring procedure for three distinct long lines of arbitrary sizes and otherwise pairs. -/
def ThreeAnchorInput : Prop :=
  ∀ (F : Family 13) (A B C : Line 13), (∀ L ∈ F, 2 ≤ L.card) → Linear F →
    A ∈ F → B ∈ F → C ∈ F → A ≠ B → A ≠ C → B ≠ C →
    3 ≤ A.card → 3 ≤ B.card → 3 ≤ C.card →
    (∀ L ∈ F, 3 ≤ L.card → L = A ∨ L = B ∨ L = C) → ∃ c, Proper F c

private theorem cap_five (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : 69 ≤ F.card) :
    ∀ L ∈ F, 2 ≤ L.card ∧ L.card ≤ 5 := by
  intro L hl
  refine ⟨size L hl,?_⟩
  have total := excess_count F size linear cover
  have term : excess L ≤ ∑ a ∈ F, excess a := single_le_sum (f := excess) (by intros; omega) hl
  by_contra! h
  have large := Nat.choose_le_choose 2 (show 6 ≤ L.card by omega)
  change 15 ≤ L.card.choose 2 at large
  change L.card.choose 2 - 1 ≤ ∑ a ∈ F, excess a at term
  omega

private theorem short_budget (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : 69 ≤ F.card) :
    2*count F 3 + 5*count F 4 + 9*count F 5 + F.card = 78 := by
  have total := EFL13Geometry.weighted F size linear cover
  simp only [EFL13Profiles.weight, EFL13Profiles.costs, EFL13Geometry.counts] at total
  have cap := cap_five F size linear cover m
  have zero (k : ℕ) (large : 6 ≤ k) : count F k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L hl
    obtain ⟨hl,eq⟩ := mem_filter.mp hl
    have := cap L hl
    omega
  simp only [zero 6 (by decide),zero 7 (by decide),zero 8 (by decide),zero 9 (by decide),
    zero 10 (by decide),zero 11 (by decide),zero 12 (by decide),zero 13 (by decide),
    Nat.mul_zero,Nat.add_zero] at total
  omega

theorem shape_72 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 72) : Shape F 3 0 0 := by
  have budget := short_budget F size linear cover (by omega)
  have p : count F 5 = 0 := by omega
  have q : count F 4 = 0 ∨ count F 4 = 1 := by omega
  rcases q with q | q
  · exact ⟨by omega, q, p, cap_five F size linear cover (by omega)⟩
  · omega

theorem shape_70 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 70) : Shape F 4 0 0 := by
  have budget := short_budget F size linear cover (by omega)
  have p : count F 5 = 0 := by omega
  have q : count F 4 = 0 ∨ count F 4 = 1 := by omega
  rcases q with q | q
  · exact ⟨by omega, q, p, cap_five F size linear cover (by omega)⟩
  · omega

theorem shape_69 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 69) :
    Shape F 2 1 0 ∨ Shape F 0 0 1 := by
  have budget := short_budget F size linear cover (by omega)
  have cap := cap_five F size linear cover (by omega)
  by_cases noFive : count F 5 = 0
  · exact Or.inl ⟨by omega, by omega, noFive, cap⟩
  · exact Or.inr ⟨by omega, by omega, by omega, cap⟩

private theorem no_length {F : Family 13} {L : Line 13} {k : ℕ}
    (empty : count F k = 0) (hl : L ∈ F) : L.card ≠ k := by
  intro eq
  have pos : 0 < (F.filter fun x => x.card = k).card := card_pos.mpr ⟨L, mem_filter.mpr ⟨hl,eq⟩⟩
  change (F.filter fun x => x.card = k).card = 0 at empty
  omega

theorem colour_72 (input : ThreeTripleInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 72) : ∃ c, Proper F c := by
  obtain ⟨three,q,p,cap⟩ := shape_72 F size linear cover m
  let T := F.filter fun L => L.card = 3
  obtain ⟨A,B,C,ab,ac,bc,tr⟩ := card_eq_three.mp (show T.card = 3 from three)
  have ha : A ∈ T := by rw [tr]; simp
  have hb : B ∈ T := by rw [tr]; simp
  have hc : C ∈ T := by rw [tr]; simp
  obtain ⟨aF,a3⟩ := mem_filter.mp ha
  obtain ⟨bF,b3⟩ := mem_filter.mp hb
  obtain ⟨cF,c3⟩ := mem_filter.mp hc
  apply input F A B C size linear aF bF cF ab ac bc a3 b3 c3
  intro L hl big
  have low := cap L hl
  have l4 := no_length q hl
  have l5 := no_length p hl
  have mem : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
  simpa [tr] using mem

theorem colour_from_71 (input : ThreeTripleInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : 71 ≤ F.card) : ∃ c, Proper F c := by
  by_cases middle : F.card = 72
  · exact colour_72 input F size linear cover middle
  · exact EFLIntervals.top_band F size linear cover (by omega)

/-- Only the mixed three-anchor profile at 69 requires new colour input. -/
theorem colour_69 (mixed : ∀ F : Family 13, Linear F → Covers F → Shape F 2 1 0 → ∃ c, Proper F c)
    (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F) (cover : Covers F)
    (m : F.card = 69) : ∃ c, Proper F c := by
  rcases shape_69 F size linear cover m with h | ⟨t,q,p,cap⟩
  · exact mixed F linear cover h
  · apply EFLIntervals.at_most_two F size linear
    have sub : longLines F ⊆ F.filter (fun L => L.card = 5) := by
      intro L hl
      obtain ⟨hm,big⟩ := mem_filter.mp hl
      have low := cap L hm
      have l3 := no_length t hm
      have l4 := no_length q hm
      exact mem_filter.mpr ⟨hm,by omega⟩
    change (F.filter fun L => L.card = 5).card = 1 at p
    have bound := card_le_card sub
    change (longLines F).card ≤ 2
    omega

private theorem long_bound {F : Family 13} {t q p : ℕ} (h : Shape F t q p) :
    (longLines F).card ≤ t + q + p := by
  obtain ⟨ht,hq,hp,cap⟩ := h
  let S (k : ℕ) := F.filter fun L => L.card = k
  have sub : longLines F ⊆ S 3 ∪ S 4 ∪ S 5 := by
    intro L hl
    obtain ⟨hm,big⟩ := mem_filter.mp hl
    have low := cap L hm
    simp only [S,mem_union,mem_filter,hm,true_and]
    omega
  have all := card_le_card sub
  have left := card_union_le (S 3) (S 4)
  have both := card_union_le (S 3 ∪ S 4) (S 5)
  change (S 3).card = t at ht
  change (S 4).card = q at hq
  change (S 5).card = p at hp
  omega

theorem at_most_three (input : ThreeAnchorInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (few : (longLines F).card ≤ 3) : ∃ c, Proper F c := by
  by_cases two : (longLines F).card ≤ 2
  · exact EFLIntervals.at_most_two F size linear two
  obtain ⟨A,B,C,ab,ac,bc,tr⟩ := card_eq_three.mp (show (longLines F).card = 3 by omega)
  have ha : A ∈ longLines F := by rw [tr]; simp
  have hb : B ∈ longLines F := by rw [tr]; simp
  have hc : C ∈ longLines F := by rw [tr]; simp
  obtain ⟨aF,a3⟩ := mem_filter.mp ha
  obtain ⟨bF,b3⟩ := mem_filter.mp hb
  obtain ⟨cF,c3⟩ := mem_filter.mp hc
  apply input F A B C size linear aF bF cF ab ac bc a3 b3 c3
  intro L hl big
  have mem : L ∈ longLines F := mem_filter.mpr ⟨hl,big⟩
  simpa [tr] using mem

theorem colour_three_band (input : ThreeAnchorInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 69 ∨ 71 ≤ F.card) : ∃ c, Proper F c := by
  rcases m with m | m
  · apply colour_69 _ F size linear cover m
    intro G lin _cov sh
    exact at_most_three input G (fun L hl => (sh.2.2.2 L hl).1) lin (long_bound sh)
  · apply colour_from_71 _ F size linear cover m
    intro G A B C small lin hA hB hC ab ac bc a b c rest
    exact input G A B C small lin hA hB hC ab ac bc a.ge b.ge c.ge rest

end EFLPairs.Exact13
