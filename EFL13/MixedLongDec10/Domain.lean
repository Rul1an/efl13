module
public import EFL13.Outer.OuterCore
public import EFL13.F2Q0.ColorBitCheck
public import EFL13.PairCompletion
@[expose] public section

namespace EFLMixedLong
open EFLTree EFLMask Finset EFLTwoFivesTwoQuads EFLFastCheck EFL13Geometry
theorem colour_of_domain {Q : Family} {core : Core} {cs : List Nat}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : EFL13Geometry.Linear Q)
    (shape : (Q.filter (4 ≤ ·.card)).image mask = core.toFinset)
    (hcs : rootActive core = cs)
    (rows : ∀ F, EFLTree.Linear 13 F → (∀ a, F a → a ∈ cs) → Colourable 13 13 F) :
    EFL13Completion.Colorable Q := by
  obtain ⟨col,hcol⟩ : Colourable 13 13 (encoded Q) := by
    apply rows _ (encoded_linear linear)
    intro a ha
    rw [← hcs]
    have required : ∀ b ∈ core, encoded Q b := by
      intro b hb
      obtain ⟨B,hB,eq⟩ := mem_image.mp (shape.symm ▸ List.mem_toFinset.mpr hb)
      exact ⟨B,(mem_filter.mp hB).1,eq⟩
    apply mem_restrictBy (encoded_linear linear) required ha
    obtain ⟨L,hL,rfl⟩ := ha
    by_cases long : 4 ≤ L.card
    · exact List.mem_append_left _ (List.mem_toFinset.mp (shape ▸
        mem_image_of_mem mask (mem_filter.mpr ⟨hL,long⟩)))
    · have := size L hL
      exact List.mem_append_right _ (mem_shortMasks (EFLFastCheck.short_of_card L (by omega)))
  obtain ⟨c,hc⟩ := subtype_pullback (F := Q) ⟨col,hcol⟩
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩
end EFLMixedLong
