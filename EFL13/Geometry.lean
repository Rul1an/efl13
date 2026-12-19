module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import EFL13.Profiles
@[expose] public section

namespace EFL13Geometry
open Finset

abbrev Line := Finset (Fin 13)
abbrev Family := Finset Line

/-- Different lines meet at most once. -/
def Linear (F : Family) : Prop :=
  ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1

/-- Every distinct pair of points is covered. -/
def Covers (F : Family) : Prop :=
  ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L

theorem pair_count (F : Family) (linear : Linear F) (cover : Covers F) :
    ∑ L ∈ F, L.card.choose 2 = 78 := by
  classical
  have disjoint : (F : Set Line).PairwiseDisjoint (fun L => L.powersetCard 2) := by
    intro L hL M hM hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨hl, hs⟩ := mem_powersetCard.mp hp
    have hm := (mem_powersetCard.mp hq).1
    have bound := card_le_card (show p ⊆ L ∩ M from fun x hx => mem_inter.mpr ⟨hl hx, hm hx⟩)
    have small := linear L hL M hM hne
    omega
  have union_eq : F.biUnion (fun L => L.powersetCard 2) = (univ : Line).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨L, _, hl⟩ := mem_biUnion.mp hp
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hl).2⟩
    · intro hp
      have hs := (mem_powersetCard.mp hp).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs
      obtain ⟨L, hL, hx, hy⟩ := cover x y hxy
      exact mem_biUnion.mpr ⟨L, hL, mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, hs⟩⟩
  calc
    _ = ∑ L ∈ F, (L.powersetCard 2).card := by simp only [card_powersetCard]
    _ = (F.biUnion (fun L => L.powersetCard 2)).card := (card_biUnion disjoint).symm
    _ = 78 := by rw [union_eq, card_powersetCard]; decide

def count (F : Family) (k : ℕ) := (F.filter fun L => L.card = k).card

def counts (F : Family) : List ℕ :=
  [count F 3, count F 4, count F 5, count F 6, count F 7, count F 8, count F 9,
   count F 10, count F 11, count F 12, count F 13]

theorem weighted (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) :
    EFL13Profiles.weight EFL13Profiles.costs (counts F) + F.card = 78 := by
  classical
  have bounded : ∀ L ∈ F, L.card ∈ range 14 := by
    intro L _
    have bound := card_le_univ L
    simp at bound
    exact mem_range.mpr (by omega)
  have grouped := sum_fiberwise_of_maps_to' bounded (fun k : ℕ => k.choose 2)
  have hsum : ∑ k ∈ range 14, count F k * k.choose 2 = 78 := by
    simpa [sum_const, nsmul_eq_mul, count, pair_count F linear cover] using grouped
  have hcard : F.card = ∑ k ∈ range 14, count F k := card_eq_sum_card_fiberwise bounded
  have vanish (k : ℕ) (hk : k < 2) : count F k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L hL
    obtain ⟨hm, he⟩ := mem_filter.mp hL
    have := size L hm
    omega
  have h0 := vanish 0 (by decide)
  have h1 := vanish 1 (by decide)
  simp only [sum_range_succ, sum_range_zero, Nat.choose, Nat.reduceAdd, h0, h1,
    mul_zero, mul_one, zero_add] at hsum hcard
  simp only [EFL13Profiles.weight, EFL13Profiles.costs, counts]
  omega

theorem listed (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) :
    counts F ∈ EFL13Profiles.enumerate EFL13Profiles.costs (78-F.card) :=
  EFL13Profiles.listed_of_pair_count (counts F) F.card rfl (weighted F size linear cover)

end EFL13Geometry
