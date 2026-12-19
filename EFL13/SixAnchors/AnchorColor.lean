module
public import EFL13.SixAnchors.AnchorReach
public import EFL13.Decode
public import EFL13.PairCompletion
@[expose] public section

namespace EFLOuter
open Finset EFL13Geometry

/-- One mask-colouring proof per normalized row suffices for arbitrary original point names. -/
theorem color_from_anchor_rows {Q : Family} {k d : Nat}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (hd : 3 ≤ d) (enough : k ≤ count Q d) (T : Nat → Tab)
    (root : Tab.Mem 0 (T 0))
    (levels : ∀ i < k, (T i).all (parentOK (T (i+1)) d) = true)
    (rows : ∀ c, Tab.Mem c (T k) → ∀ F : Nat → Prop, EFLTree.Linear 13 F →
      (∀ a ∈ unpack 16 c, F a) → (∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) →
      EFLTree.Colourable 13 13 F) : EFL13Completion.Colorable Q := by
  obtain ⟨c, hc, τ, includes⟩ := reach_selected_anchors lin hd enough T root levels
  let F (a : Nat) := ∃ L ∈ Q, EFLMask.mask (L.map τ) = a
  have inj : Function.Injective (fun L : Line => EFLMask.mask (L.map τ)) :=
    EFLMask.mask_injective.comp (Finset.map_injective τ)
  have ov (A B : Line) :
      EFLTree.overlap 13 (EFLMask.mask (A.map τ)) (EFLMask.mask (B.map τ)) = (A ∩ B).card := by
    rw [EFLMask.overlap_mask, ← Finset.map_inter, Finset.card_map]
  have linear : EFLTree.Linear 13 F := by
    rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ne
    rw [ov]
    exact lin A hA B hB (fun e => ne (congrArg (fun L : Line => EFLMask.mask (L.map τ)) e))
  have fixed (a) (ha : a ∈ unpack 16 c) : F a := mem_image.mp (includes (List.mem_toFinset.mpr ha))
  have sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨EFLMask.mask_lt _, by simpa [ov] using size A hA⟩
  obtain ⟨col, proper⟩ := rows c hc F linear fixed sizes
  refine ⟨fun L => col (EFLMask.mask (L.val.map τ)), ?_⟩
  rintro A B ne ⟨x,xa,xb⟩
  exact proper _ _ ⟨A.val,A.property,rfl⟩ ⟨B.val,B.property,rfl⟩
    (fun e => ne (Subtype.ext (inj e))) (by rw [ov]; exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)

end EFLOuter
