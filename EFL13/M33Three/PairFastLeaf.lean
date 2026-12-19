module
public import EFL13.M33Three.PairLeaf
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFLMask EFLTree EFLTwoFivesTwoQuads EFLFastCheck

def short_with (ms : List Nat) : List Nat :=
  ms ++ (shortMasks 13).filter fun a => ms.all fun m => fkeep m a

private theorem kept {F : Nat → Prop} (lin : EFLTree.Linear 13 F)
    {a m : Nat} (ha : F a) (hm : F m) : fkeep m a = true := by
  by_cases eq : m = a
  · simp [fkeep,eq]
  · unfold fkeep
    by_contra bad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at bad
    obtain ⟨⟨_,two⟩,small⟩ := bad
    have ov := two_of_bits (x := a) small (by rw [Nat.and_comm a m]; exact two)
    rw [overlap_comm] at ov
    have := lin _ _ hm ha eq
    omega

theorem pair_fast_leaf (S : Family) (ms : List Nat) (classes : List (List Nat))
    (mask_eq : S.image EFLMask.mask = ms.toFinset)
    (pal : EFLFastCheck.leafOK (short_with ms) classes = true) : CoreSol S := by
  apply geometric_core S ms mask_eq
  intro Q lin size req big
  have contains : ∀ a, encoded Q a → a ∈ short_with ms := by
    rintro a ⟨L,hL,rfl⟩
    by_cases large : 4 ≤ L.card
    · exact List.mem_append_left _ (big _ hL large)
    · apply List.mem_append_right _
      have lower := size L hL
      exact List.mem_filter.mpr ⟨mem_shortMasks (short_of_card L (by omega)),
        List.all_eq_true.mpr (fun m hm => kept (encoded_linear lin) ⟨L,hL,rfl⟩ (req m hm))⟩
  obtain ⟨c,hc⟩ := subtype_pullback (EFLFastCheck.leaf_sound (encoded_linear lin) contains pal)
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,Finset.mem_inter.mpr ⟨xa,xb⟩⟩⟩

end EFL13M33Three
