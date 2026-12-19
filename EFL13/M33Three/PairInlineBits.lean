module
public import EFL13.M33Three.PairInline
@[expose] public section
namespace EFLPairDerivation.Inline
open EFLWordCover EFLPaintedLeaf EFLMaskTable EFL13M33Stars

private theorem bit_mem (x : Nat) (xs : List Nat) :
    (lineBits xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [lineBits]
  | cons y ys ih => simp only [lineBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons,decide_eq_true_eq]; grind

theorem rename {src dst : List Nat} (w : Nat)
    (ok : (image w 8191 == 8191 && lineBits (src.map (image w)) == lineBits dst) = true)
    (h : Done dst) : Done src := by
  apply Done.rename w _ h
  obtain ⟨perm,eq⟩ := Bool.and_eq_true_iff.mp ok
  have same (x : Nat) : x ∈ src.map (image w) ↔ x ∈ dst := by
    rw [← bit_mem, ← bit_mem, eq_of_beq eq]
  simp only [moved,Bool.and_eq_true]
  exact ⟨⟨perm,List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr ((same x).mp hx))⟩,
    List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr ((same x).mpr hx))⟩

theorem slot {ms ls slot : List Nat} {b x y : Nat} (h : Excludes ms b)
    (tab : (EFLTree.shortMasks 13).filter (through x y) = slot)
    (ok : decide (x < 13 ∧ y < 13 ∧ x ≠ y) && bounded ms &&
      ms.all (fun a => !through x y a || allowed ms ls a) &&
      slot.all (fun a => ls.contains a || b.testBit a) = true) : branches ms x y ls = true := by
  apply branches_of_slot tab
  obtain ⟨previous,last⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨previous, List.all_eq_true.mpr ?_⟩
  intro a ha
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp last a ha) with keepA|blocked
  · exact Bool.or_eq_true_iff.mpr (Or.inl keepA)
  · rw [← tab] at ha
    simp [allowed,h a (List.mem_filter.mp ha).1 blocked]
end EFLPairDerivation.Inline
