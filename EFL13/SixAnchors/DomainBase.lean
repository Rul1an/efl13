module
public import EFL13.Outer.OuterBits
public import EFL13.MaskBridge
@[expose] public section

namespace EFLSixAnchors
open Finset

/-- Generate all masks of rank at least two compatible with the fixed core,
    including the core masks explicitly. -/
def domainCandidates (core : List Nat) : List Nat :=
  core ++ (List.range 12).flatMap (fun k => EFLOuter.gen core 13 (k + 2) 8191)

/-- The certificate only checks containment. The active order is left available to
    whichever certificate consumes the domain. -/
def domainOK (core active : List Nat) : Bool :=
  (domainCandidates core).all (fun mask => active.contains mask)

private theorem bits_below {a i : Nat} (ha : a < 8192) (bi : i ∈ a.bitIndices.toFinset) :
    i < 13 := by
  by_contra! hi
  have pow : 8192 ≤ (2 : Nat)^i := by
    exact Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hi
  have b : 2^i ≤ ∑ j ∈ a.bitIndices.toFinset, (2 : Nat)^j := single_le_sum (by simp) bi
  rw [sum_toFinset_bitIndices_two_pow] at b
  omega

private theorem overlap_self_bits {a : Nat} (ha : a < 8192) :
    EFLTree.overlap 13 a a = a.bitIndices.toFinset.card := by
  let L := (List.range 13).filter (fun i => a.testBit i && a.testBit i)
  have dn : L.Nodup := List.Nodup.filter _ List.nodup_range
  have eq : L.toFinset = a.bitIndices.toFinset := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_self,Nat.mem_bitIndices]
    exact ⟨And.right,fun h => ⟨bits_below ha (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr h)),h⟩⟩
  change L.length = _
  rw [← List.toFinset_card_of_nodup dn,eq]

theorem domainCandidates_complete (core : List Nat) (F : Nat → Prop)
    (lin : EFLTree.Linear 13 F) (fixed : ∀ a ∈ core, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ domainCandidates core := by
  intro a fa
  rw [domainCandidates,List.mem_append]
  by_cases ac : a ∈ core
  · exact Or.inl ac
  right
  let S := a.bitIndices.toFinset
  obtain ⟨small,size⟩ := sizes a fa
  have below (i : Nat) (hi : i ∈ S) : i < 13 := bits_below small hi
  have sub : S ⊆ range 13 := fun i hi => mem_range.mpr (below i hi)
  have up := card_le_card sub
  rw [card_range] at up
  rw [overlap_self_bits small] at size
  change 2 ≤ S.card at size
  have fresh (x : Nat) (xs : x ∈ S) (y : Nat) (ys : y ∈ S) (xy : x ≠ y) :
      (EFLOuter.adj core x).testBit y = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨r,rc,rx,ry⟩ := (EFLOuter.testBit_adj core x y).mp bad
    let L := (List.range 13).filter (fun i => a.testBit i && r.testBit i)
    have inside : ({x,y} : Finset Nat) ⊆ L.toFinset := by
      have xm : x ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (below x xs),Bool.and_eq_true_iff.mpr ⟨Nat.mem_bitIndices.mp
          (List.mem_toFinset.mp xs),rx⟩⟩)
      have ym : y ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (below y ys),Bool.and_eq_true_iff.mpr ⟨Nat.mem_bitIndices.mp
          (List.mem_toFinset.mp ys),ry⟩⟩)
      exact insert_subset xm (singleton_subset_iff.mpr ym)
    have sz := card_le_card inside
    have dn : L.Nodup := List.Nodup.filter _ List.nodup_range
    rw [card_pair xy,List.toFinset_card_of_nodup dn] at sz
    change 2 ≤ EFLTree.overlap 13 a r at sz
    have upper := lin a r fa (fixed r rc) (fun e => ac (e ▸ rc))
    omega
  have h := EFLOuter.gen_complete core 13 S.card 8191 S le_rfl below rfl
    (fun x hx => EFLOuter.testBit_full (below x hx)) fresh
  change ∑ x ∈ a.bitIndices.toFinset, 2 ^ x ∈ EFLOuter.gen core 13 S.card 8191 at h
  rw [sum_toFinset_bitIndices_two_pow] at h
  refine List.mem_flatMap.mpr ⟨S.card - 2,List.mem_range.mpr (by omega),?_⟩
  rw [show S.card - 2 + 2 = S.card by omega]
  exact h

theorem domainCover {core active : List Nat} (verified : domainOK core active = true)
    (F : Nat → Prop) (lin : EFLTree.Linear 13 F) (fixed : ∀ a ∈ core, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active := by
  intro a ha
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp verified a (domainCandidates_complete core F lin fixed sizes a ha))

end EFLSixAnchors
