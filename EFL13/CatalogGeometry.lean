module
public import EFL13.CatalogCore
@[expose] public section

namespace EFLThree.Catalog
open EFLThree

/-- Pairwise intersections of size at most one give exactly nine possible
patterns for the four Venn cells occupied by at least two of the anchors. -/
theorem shape_cases (ab ac bc abc : ℕ)
    (hab : ab+abc ≤ 1) (hac : ac+abc ≤ 1) (hbc : bc+abc ≤ 1) :
    (ab=0 ∧ ac=0 ∧ bc=0 ∧ abc=0) ∨ (ab=1 ∧ ac=0 ∧ bc=0 ∧ abc=0) ∨
    (ab=0 ∧ ac=1 ∧ bc=0 ∧ abc=0) ∨ (ab=1 ∧ ac=1 ∧ bc=0 ∧ abc=0) ∨
    (ab=0 ∧ ac=0 ∧ bc=1 ∧ abc=0) ∨ (ab=1 ∧ ac=0 ∧ bc=1 ∧ abc=0) ∨
    (ab=0 ∧ ac=1 ∧ bc=1 ∧ abc=0) ∨ (ab=1 ∧ ac=1 ∧ bc=1 ∧ abc=0) ∨
    (ab=0 ∧ ac=0 ∧ bc=0 ∧ abc=1) := by omega

/-- The nonempty membership masks 1,2,4 are the free counters in wanted. -/
theorem key_mem_wanted (A B C : Line) (ha : 3 ≤ A.card)
    (hb : 3 ≤ B.card) (hc : 3 ≤ C.card) :
    key A B C ∈ wanted (signature A B C 3) (signature A B C 5)
      (signature A B C 6) (signature A B C 7) := by
  let s := signature A B C
  have V := valid_signature A B C
  have total : s 0+s 1+s 2+s 3+s 4+s 5+s 6+s 7=13 := V.total
  have a : s 1+s 3+s 5+s 7=A.card := V.cardA
  have b : s 2+s 3+s 6+s 7=B.card := V.cardB
  have c : s 4+s 5+s 6+s 7=C.card := V.cardC
  have ok : s 1+s 2+s 4+s 3+s 5+s 6+s 7 ≤ 13 ∧
      3 ≤ s 1+s 3+s 5+s 7 ∧ 3 ≤ s 2+s 3+s 6+s 7 ∧ 3 ≤ s 4+s 5+s 6+s 7 := by
    exact ⟨by omega,by omega,by omega,by omega⟩
  have outside : s 0=13-(s 1+s 2+s 4+s 3+s 5+s 6+s 7) := by omega
  change key A B C ∈ wanted (s 3) (s 5) (s 6) (s 7)
  unfold wanted
  refine List.mem_flatMap.mpr ⟨s 1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s 2,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨s 4,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left ok, Option.some.injEq]
  change _ = Key.mk (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  rw [outside]

private theorem join_shapes (k : Key) (ab ac bc abc : ℕ)
    (hab : ab+abc ≤ 1) (hac : ac+abc ≤ 1) (hbc : bc+abc ≤ 1)
    (member : k ∈ wanted ab ac bc abc) : k ∈ allWanted := by
  rcases shape_cases ab ac bc abc hab hac hbc with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp only [allWanted,List.mem_append,member,true_or,or_true]

theorem geometry_mem (A B C : Line) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (hc : 3 ≤ C.card) (hab : (A∩B).card ≤ 1) (hac : (A∩C).card ≤ 1)
    (hbc : (B∩C).card ≤ 1) : key A B C ∈ allWanted := by
  have V := valid_signature A B C
  exact join_shapes _ _ _ _ _ (V.cardAB.trans_le hab) (V.cardAC.trans_le hac)
    (V.cardBC.trans_le hbc) (key_mem_wanted A B C ha hb hc)

end EFLThree.Catalog
