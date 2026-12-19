module
public import EFL13.MixedHall.Core
public import EFL13.MixedPairs.OneQuad
@[expose] public section

namespace EFLMixedHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star EFLMixedPairs

theorem pair_pressure {Q R : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    {seed : EFL13Geometry.Line → Nat} (paired : PairFib (bulk Q) seed) (weight : Weight (bulk Q) seed)
    (crit : Critical Q seed R) {x y : Fin 13} (ne : x ≠ y) (edge : spoke x y ∈ R) :
    3 ≤ (thru R x).card / 2 + (thru R y).card / 2 := by
  classical
  by_contra! low
  let G := R \ rowFamily x {y}
  have sub : rowFamily x {y} ⊆ R := by simpa [rowFamily] using edge
  apply no_row g rk paired weight crit crit.inside x {y} (singleton_nonempty _) (by simpa using ne) sub
  have bound (z : Fin 13) (hz : z ∈ spoke x y) :
      boundDeg R G z = (12 - (thru R z).card)/2 + ((thru R z).card - 1) := by
    have eq : thru G z = (thru R z).erase (spoke x y) := by
      ext L
      simp only [G, rowFamily, image_singleton, thru, mem_filter, mem_sdiff, mem_singleton, mem_erase]
      tauto
    unfold boundDeg tdeg
    have hit : spoke x y ∈ thru R z := mem_filter.mpr ⟨edge,hz⟩
    rw [eq,card_erase_of_mem hit]
  have lim (z : Fin 13) : (thru R z).card ≤ 12 := by
    have t := local_budget g z
    have le := card_le_card (filter_subset_filter (fun L => z ∈ L) crit.inside)
    change (thru R z).card ≤ (thru (P Q) z).card at le
    change (thru (P Q) z).card + 2*(thru (bulk Q) z).card ≤ 12 at t
    omega
  have xx : x ∈ spoke x y := by simp [spoke]
  have yy : y ∈ spoke x y := by simp [spoke]
  have pos (z : Fin 13) (hz : z ∈ spoke x y) : 0 < (thru R z).card :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨edge,hz⟩⟩
  have total : boundDeg R G x + boundDeg R G y < 13 := by
    rw [bound x xx,bound y yy]
    have := lim x; have := lim y; have := pos x xx; have := pos y yy
    omega
  intro U hu non
  have eq : U = {y} := by
    have inc := mem_powerset.mp hu
    obtain ⟨v,hv⟩ := non
    have vy := mem_singleton.mp (inc hv)
    exact Subset.antisymm inc (singleton_subset_iff.mpr (vy ▸ hv))
  subst U
  change numerical R G x {y} (fun _ => 0)
  simp only [numerical,card_singleton]
  exact ⟨by omega,Or.inl ⟨y,mem_singleton_self _,by omega⟩⟩

theorem odd_loss {S R : Family} (sub : R ⊆ S) (pairs : ∀ L ∈ S, L.card = 2) :
    (oddSites S).card ≤ (oddSites R).card + 2*(S.card-R.card) := by
  classical
  let A := S \ R
  have hits : oddSites S ⊆ oddSites R ∪ A.biUnion id := by
    intro x hx
    by_cases h : x ∈ A.biUnion id
    · exact mem_union_right _ h
    · have eq : thru S x = thru R x := by
        ext L
        constructor
        · intro l
          obtain ⟨ls,xl⟩ := mem_filter.mp l
          apply mem_filter.mpr
          refine ⟨?_,xl⟩
          by_contra miss
          exact h (mem_biUnion.mpr ⟨L,mem_sdiff.mpr ⟨ls,miss⟩,xl⟩)
        · intro l
          exact mem_filter.mpr ⟨sub (mem_filter.mp l).1,(mem_filter.mp l).2⟩
      have hh := (mem_filter.mp hx).2
      apply mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      change (thru S x).card % 2 = 1 at hh
      change (thru R x).card % 2 = 1
      rwa [← eq]
  have cap : (A.biUnion id).card ≤ 2*A.card := calc
    _ ≤ ∑ L ∈ A, (id L).card := card_biUnion_le
    _ = ∑ _L ∈ A, 2 := sum_congr rfl (fun L l => pairs L (mem_sdiff.mp l).1)
    _ = _ := by simp [Nat.mul_comm]
  have d : A.card = S.card - R.card := card_sdiff_of_subset sub
  have bound := (card_le_card hits).trans (card_union_le _ _)
  omega

end EFLMixedHall
