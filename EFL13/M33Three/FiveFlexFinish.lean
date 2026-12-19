module
public import EFL13.M33Three.FiveFlexPair
public import EFL13.M33Three.FiveFlexTwo

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFL13Completion EFL13Geometry
variable {F : Family} {L : Line}

theorem outEq : FiveFree.exterior F L = outer F L := by
  ext M
  simp [FiveFree.exterior,outer,LL.Out,and_assoc,and_comm,and_left_comm]

theorem twoApart (S : Sparse F L) (many : 8 ≤ count F 3)
    (two : (outer F L).card = 2)
    (apart : (outer F L : Set Line).PairwiseDisjoint id) : Colorable F := by
  rcases Nat.lt_or_ge (light F L).card 3 with h|h
  · rw [← outEq] at apart
    exact apartFew S.g.linear S.g.size S.hl S.five S.cap apart (by omega)
  exact twoLight S many two h

theorem limitApart (five : L.card = 5)
    (apart : (outer F L : Set Line).PairwiseDisjoint id) :
    (outer F L).card ≤ 2 := by
  let D := outer F L
  have sub : D.biUnion id ⊆ univ \ L := by
    intro x h
    obtain ⟨M,m,hx⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 hx⟩
  have sz (M) (h : M ∈ D) : (id M).card = 3 := (mem_filter.mp h).2
  have le := card_le_card sub
  rw [card_biUnion apart,sum_congr rfl sz,sum_const,smul_eq_mul,card_sdiff_of_subset
    (subset_univ L),five] at le
  have thirteen : (univ : Line).card = 13 := rfl
  change D.card ≤ 2
  omega

def Tail (F : Family) (L : Line) :=
  (outer F L).card ≤ 1 ∧ 3 ≤ (light F L).card ∧ count F 3 < 12 + (outer F L).card

theorem apartTail (S : Sparse F L) (many : 8 ≤ count F 3)
    (apart : (outer F L : Set Line).PairwiseDisjoint id) :
    Colorable F ∨ Tail F L := by
  have high := limitApart S.five apart
  by_cases two : (outer F L).card = 2
  · exact Or.inl (twoApart S many two apart)
  rw [← outEq] at apart
  rcases Nat.lt_or_ge (light F L).card 3 with h|h
  · exact Or.inl (apartFew S.g.linear S.g.size S.hl S.five S.cap apart (by omega))
  rcases Nat.lt_or_ge (count F 3) (12 + (outer F L).card) with b|b
  · exact Or.inr ⟨by omega,h,b⟩
  rw [← outEq] at b
  exact Or.inl (FiveFree.matching S.g.linear S.g.size S.hl S.five S.cap apart b)

theorem tailOnly (base : Last11) (S : Sparse F L) (many : 8 ≤ count F 3) :
    Colorable F ∨ Tail F L := by
  rcases fromEleven base S many with done|⟨apart,_⟩
  · exact Or.inl done
  exact apartTail S many apart

theorem thirteen (base : Last11) (S : Sparse F L) (many : 13 ≤ count F 3) :
    Colorable F := by
  rcases tailOnly base S (by omega) with done|⟨h,_,b⟩
  · exact done
  omega

end EFL13M33Three.Vacancy.Flex
