module
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Card
public import EFL13.Tree
@[expose] public section

/-! Transport of mask certificates to point-set lines with no cardinality assumption on the family. -/
namespace EFLMask

def mask {n : ℕ} (a : Finset (Fin n)) : ℕ := ∑ x ∈ a, 2^x.val

private theorem indices_mask {n : ℕ} (a : Finset (Fin n)) :
    (mask a).bitIndices.toFinset = a.map Fin.valEmbedding := by
  have h := Finset.toFinset_bitIndices_sum_two_pow (a.map Fin.valEmbedding)
  simpa [mask] using h

@[simp] theorem testBit_mask {n : ℕ} (a : Finset (Fin n)) (i : ℕ) :
    (mask a).testBit i = true ↔ i ∈ a.map Fin.valEmbedding := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, indices_mask]

theorem mask_injective {n : ℕ} : Function.Injective (@mask n) := by
  intro a b h
  have hsets := congrArg (fun m : ℕ => m.bitIndices.toFinset) h
  rw [indices_mask, indices_mask] at hsets
  exact Finset.map_injective Fin.valEmbedding hsets

theorem overlap_mask {n : ℕ} (a b : Finset (Fin n)) :
    EFLTree.overlap n (mask a) (mask b) = (a ∩ b).card := by
  let l := (List.range n).filter (fun i => (mask a).testBit i && (mask b).testBit i)
  have lh : l.Nodup := List.Nodup.filter _ List.nodup_range
  have hs : l.toFinset = (a.map Fin.valEmbedding) ∩ (b.map Fin.valEmbedding) := by
    ext i
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
               testBit_mask, Finset.mem_inter]
    constructor
    · exact And.right
    · intro hab
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hab.1
      exact ⟨x.isLt, hab⟩
  change l.length = _
  rw [← List.toFinset_card_of_nodup lh, hs, ← Finset.map_inter, Finset.card_map]

def encoded {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ → Prop :=
  fun m => ∃ a ∈ F, mask a = m

theorem encoded_linear {n : ℕ} {F : Finset (Finset (Fin n))}
    (linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) : EFLTree.Linear n (encoded F) := by
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h
  rw [overlap_mask]
  exact linear a ha b hb (fun e => h (congrArg mask e))

theorem pullback {n k : ℕ} {F : Finset (Finset (Fin n))}
    (col : EFLTree.Colourable n k (encoded F)) :
    ∃ c : Finset (Fin n) → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨colour, proper⟩ := col
  refine ⟨fun a => colour (mask a), ?_⟩
  intro a ha b hb hne meet
  exact proper _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun e => hne (mask_injective e))
    (by simpa only [overlap_mask] using Finset.card_pos.mpr meet)

theorem subtype_pullback {n k : ℕ} {F : Finset (Finset (Fin n))}
    (col : EFLTree.Colourable n k (encoded F)) :
    ∃ c : ↥F → Fin k, ∀ a b : ↥F, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b := by
  obtain ⟨c,h⟩ := pullback col
  exact ⟨fun a => c a.val, fun a b hne => h _ a.property _ b.property (fun e => hne (Subtype.ext e))⟩

end EFLMask
