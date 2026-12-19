module
public import EFL13.M33Three.FourThree
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
def Hot (z : Line) (t : Line) := ¬ Disjoint z t
instance (z t : Line) : Decidable (Hot z t) := by unfold Hot; infer_instance

theorem choose {D S : Family} {z : Line} (size : D.card = 3)
    (all : (D.filter (Hot z)).card ≤ 2)
    (miss : (D \ S).card ≤ 2) (few : ((D \ S).filter (Hot z)).card ≤ 1) :
    ∃ T ∈ D, T ∈ S ∧ ∃ A B, A ≠ B ∧ D.erase T = {A,B} ∧ Disjoint z A := by
  have pick : ∃ T ∈ D, T ∈ S ∧ ((D.erase T).filter (Hot z)).card ≤ 1 := by
    by_cases h : (D.filter (Hot z)).card ≤ 1
    · obtain ⟨T,ht,n⟩ := exists_mem_notMem_of_card_lt_card
        (show (D \ S).card < D.card by omega)
      exact ⟨T,ht,by simpa [ht] using n,(card_le_card
        (filter_subset_filter _ (erase_subset _ _))).trans h⟩
    obtain ⟨T,ht,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((D \ S).filter (Hot z)).card < (D.filter (Hot z)).card by omega)
    obtain ⟨td,hot⟩ := mem_filter.mp ht
    refine ⟨T,td,?_,?_⟩
    · by_contra no
      exact n (mem_filter.mpr ⟨mem_sdiff.mpr ⟨td,no⟩,hot⟩)
    rw [filter_erase,card_erase_of_mem ht]
    omega
  obtain ⟨T,ht,mem,h⟩ := pick
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp (show (D.erase T).card = 2 by
    rw [card_erase_of_mem ht,size])
  refine ⟨T,ht,mem,?_⟩
  by_cases a : Disjoint z A
  · exact ⟨A,B,ab,eq,a⟩
  refine ⟨B,A,ab.symm,eq.trans (pair_comm _ _),?_⟩
  by_contra b
  rw [eq] at h
  have both : ({A,B} : Family).filter (Hot z) = {A,B} := by
    ext L
    simp [Hot]; grind
  rw [both,card_pair ab] at h
  omega
end EFL13M33Three.FourSpare
