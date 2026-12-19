module
public import EFL13.MaskBridge
public import EFL13.Bridge
@[expose] public section

/-! Composition with the pinned Palomar staging project. The hypothesis ranges over every
eligible point family, including configurations outside the fixed-root results. -/
namespace EFLMask

def CompleteMaskCases (n : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), (∀ a ∈ F, 2 ≤ a.card) →
    EFLTree.Linear n (encoded F) → EFLTree.Colourable n n (encoded F)

theorem dual_of_complete_mask_cases {n : ℕ} (h : CompleteMaskCases n) :
    EFLBrug.DuaalKleurbaar n := by
  intro F sizes linear
  obtain ⟨c, proper⟩ := pullback (h F sizes (encoded_linear linear))
  exact ⟨fun a => (c a).val, fun a _ => (c a).isLt,
          fun a ha b hb hn hi he => proper a ha b hb hn hi (Fin.ext he)⟩

theorem thirteen_of_complete_mask_cases (h : CompleteMaskCases 13) :
    ∀ (V : Type) (C : Erdos19.EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  fun _ C => EFLBrug.chromaticNumber_eq_of_duaalKleurbaar C (dual_of_complete_mask_cases h)

end EFLMask

