module
public import EFL13.MixedPairs.OneQuad
public import EFL13.M36.ReservePlan
@[expose] public section

namespace EFLQuadHall
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs

def expand (Q : Family) (U : Line) := Q.erase U ∪ U.powersetCard 2

theorem expanded_space {Q : Family} (g : EFLLeeg15.Lineair Q) {U : Line} (u : U ∈ Q) :
    EFLLeeg15.Lineair (expand Q U) := by
  have small {L M : Line} (inside : L ⊆ U) (m : M ∈ Q.erase U) : (L ∩ M).card ≤ 1 :=
    (card_le_card (inter_subset_inter inside (Subset.rfl : M ⊆ M))).trans (g.linear U u M (mem_erase.mp m).2 (mem_erase.mp m).1.symm)
  constructor
  · intro L l
    rcases mem_union.mp l with old | p
    · exact g.size _ (mem_of_mem_erase old)
    · exact (mem_powersetCard.mp p).2.ge
  · intro L l M m ne
    rcases mem_union.mp l with a | p <;> rcases mem_union.mp m with b | q
    · exact g.linear _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) ne
    · simpa only [inter_comm M L] using small (mem_powersetCard.mp q).1 a
    · exact small (mem_powersetCard.mp p).1 b
    · have lc := (mem_powersetCard.mp p).2
      have mc := (mem_powersetCard.mp q).2
      by_contra! h
      have one : L ∩ M = L := eq_of_subset_of_card_le inter_subset_left (by omega)
      have two : L ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ne (one.symm.trans two)
  · intro x y ne
    obtain ⟨L,l,xl,yl⟩ := g.cover x y ne
    by_cases e : L = U
    · subst L
      exact ⟨{x,y},mem_union_right _ (mem_powersetCard.mpr ⟨insert_subset xl (singleton_subset_iff.mpr yl),by simp [ne]⟩),by simp,by simp⟩
    · exact ⟨L,mem_union_left _ (mem_erase.mpr ⟨e,l⟩),xl,yl⟩

theorem expanded_data {Q : Family} (cap : ∀ L ∈ Q, L.card ≤ 4) {U : Line}
    (one : Q.filter (·.card = 4) = {U}) :
    (∀ L ∈ expand Q U, L.card ≤ 3) ∧ P (expand Q U) = EFLMixedPairs.pairs Q ∪ U.powersetCard 2 ∧
    T (expand Q U) = Q.filter (·.card = 3) := by
  have u : U ∈ Q.filter (·.card = 4) := one ▸ mem_singleton_self U
  have uc := (mem_filter.mp u).2
  have short (L) (l : L ∈ Q.erase U) : L.card ≤ 3 := by
    obtain ⟨ne,old⟩ := mem_erase.mp l
    have top := cap _ old
    have neq : L.card ≠ 4 := fun e => ne (mem_singleton.mp (one ▸ (mem_filter.mpr ⟨old,e⟩ : L ∈ Q.filter (·.card = 4))))
    omega
  have rk (L) (l : L ∈ expand Q U) : L.card ≤ 3 := by
    rcases mem_union.mp l with old | p
    · exact short _ old
    · have := (mem_powersetCard.mp p).2; omega
  refine ⟨rk,?_,?_⟩
  · ext L
    simp only [P,expand,EFLMixedPairs.pairs,mem_filter,mem_union,mem_erase]
    constructor
    · rintro ⟨old | pair,sz⟩
      · exact .inl ⟨old.2,sz⟩
      · exact .inr pair
    · rintro (⟨old,sz⟩ | pair)
      · exact ⟨.inl ⟨fun h => by subst L; omega,old⟩,sz⟩
      · exact ⟨.inr pair,(mem_powersetCard.mp pair).2⟩
  · ext L
    constructor
    · intro l
      obtain ⟨membership,lo⟩ := mem_filter.mp l
      have hi := rk _ membership
      rcases mem_union.mp membership with old | pair
      · exact mem_filter.mpr ⟨mem_of_mem_erase old,by omega⟩
      · have := (mem_powersetCard.mp pair).2; omega
    · intro l
      obtain ⟨old,sz⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨fun h => by subst L; omega,old⟩),sz.ge⟩
end EFLQuadHall
