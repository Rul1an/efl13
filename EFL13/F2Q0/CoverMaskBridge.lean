module
public import EFL13.F2Q0.CoverReduction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace EFLF2Q0
open Finset

def cellMask (A : Finset Cell) : Nat := EFLMask.mask (A.map cellCode.toEmbedding)

theorem cellMask_spec (A : Finset Cell) (i j : Coord) :
    (cellMask A).testBit (4*i.val+j.val) = true ↔ (i,j) ∈ A := by
  have eq : (cellCode (i,j)).val = 4*i.val+j.val := by
    change j.val + 4*i.val = _
    omega
  rw [← eq,cellMask,EFLMask.testBit_mask]
  exact (mem_map' Fin.valEmbedding).trans (mem_map' cellCode.toEmbedding)

def derivedMatchingMasks : Finset Nat := matchingCandidates.image cellMask

theorem layerMask_derivedMatchingMasks {T : Finset Ticket} (h : Latin T) (s : Coord) :
    layerMask T s ∈ derivedMatchingMasks :=
  mem_image.mpr ⟨layer T s,matching_mem_candidates (layer_matching h s),rfl⟩

theorem layerMask_diag {T : Finset Ticket} {d : Nat} (h : layer T 0 = diag d) :
    layerMask T 0 = cellMask (diag d) := by
  change cellMask (layer T 0) = _
  rw [h]

theorem layerMask_exclusive {T : Finset Ticket} (h : Latin T) {k s : Coord} (ne : k ≠ s)
    (i j : Coord) (hk : (layerMask T k).testBit (4*i.val+j.val) = true) :
    (layerMask T s).testBit (4*i.val+j.val) = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have a : (i,j) ∈ layer T k := mem_filter.mpr ⟨mem_univ _,(layerMask_spec T i j k).mp hk⟩
  have b : (i,j) ∈ layer T s := mem_filter.mpr ⟨mem_univ _,(layerMask_spec T i j s).mp hs⟩
  exact Finset.disjoint_left.mp (latin_layers_disjoint h ne) a b

theorem layerMask_saturated {T : Finset Ticket} (h : MaximalLatin T) (i j k : Coord) :
    (∃ s : Coord, (layerMask T s).testBit (4*i.val+j.val) = true) ∨
    (∃ v : Coord, (layerMask T k).testBit (4*i.val+v.val) = true) ∨
    (∃ u : Coord, (layerMask T k).testBit (4*u.val+j.val) = true) := by
  rcases maximal_layers_saturated h i j k with ⟨s,hs⟩ | ⟨v,hv⟩ | ⟨u,hu⟩
  · exact Or.inl ⟨s,(layerMask_spec T i j s).mpr (mem_filter.mp hs).2⟩
  · exact Or.inr (Or.inl ⟨v,(layerMask_spec T i v k).mpr (mem_filter.mp hv).2⟩)
  · exact Or.inr (Or.inr ⟨u,(layerMask_spec T u j k).mpr (mem_filter.mp hu).2⟩)

theorem layerMask_and_eq_zero {T : Finset Ticket} (h : Latin T) {k s : Coord} (ne : k ≠ s) :
    layerMask T k &&& layerMask T s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hn : n < 16
  · let p := cellCode.symm ⟨n,hn⟩
    have ep : 4*p.1.val+p.2.val = n := by
      have hp := congrArg Fin.val (cellCode.apply_symm_apply ⟨n,hn⟩)
      change p.2.val + 4*p.1.val = n at hp
      omega
    rw [← ep]
    cases hp : (layerMask T k).testBit (4*p.1.val+p.2.val) with
    | false => rfl
    | true => rw [layerMask_exclusive h ne p.1 p.2 hp]; rfl
  · have le : 16 ≤ n := by omega
    have low : layerMask T k < 2^n :=
      (layerMask_bound T k).trans_le (Nat.pow_le_pow_right (n := 2) (by decide) le)
    rw [Nat.testBit_lt_two_pow low]
    rfl

theorem maximal_layer_nonempty {T : Finset Ticket} (h : MaximalLatin T) (k : Coord) :
    (layer T k).Nonempty := by
  classical
  by_contra hn
  have empty : layer T k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  let others := (univ : Finset Coord).erase k
  have sz : others.card = 3 := by simp [others]
  have sub : (univ : Finset Cell) ⊆ others.biUnion (layer T) := by
    intro p _
    rcases p with ⟨i,j⟩
    rcases maximal_layers_saturated h i j k with ⟨s,hs⟩ | ⟨v,hv⟩ | ⟨u,hu⟩
    · have ne : s ≠ k := by rintro rfl; simp [empty] at hs
      exact mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,mem_univ _⟩,hs⟩
    · simp [empty] at hv
    · simp [empty] at hu
  have bound := card_biUnion_le_card_mul others (layer T) 4
    (fun s _ => matching_card (layer_matching h.1 s))
  have total := card_le_card sub
  have full : (univ : Finset Cell).card = 16 := by decide +kernel
  rw [full] at total
  rw [sz] at bound
  omega

theorem maximal_layerMask_ne_zero {T : Finset Ticket} (h : MaximalLatin T) (k : Coord) :
    layerMask T k ≠ 0 := by
  obtain ⟨⟨i,j⟩,ij⟩ := maximal_layer_nonempty h k
  have b := (layerMask_spec T i j k).mpr (mem_filter.mp ij).2
  intro hz
  simp [hz] at b

end EFLF2Q0
