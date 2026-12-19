module
public import EFL13.F2Q0.ColorFastCheck
public import EFL13.PairCompletion
@[expose] public section

namespace EFL13M33Three
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads Finset

/-- A fixed core may contain pairs and triples as well as all of the quads.
Every non-core line of a rank-four completion is then in the tested domain. -/
theorem of_root_domain (Q : Family) (lin : EFL13Geometry.Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (fixed active : List Nat) (required : ∀ a ∈ fixed, encoded Q a)
    (long : ∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ fixed)
    (domains : (rootActive fixed).all active.contains = true)
    (colour : ∀ F, EFLTree.Linear 13 F → (∀ a, F a → a ∈ active) → Colourable 13 13 F) :
    EFL13Completion.Colorable Q := by
  have cov {a} (ha : encoded Q a) : a ∈ active := by
    apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp domains
    apply mem_restrictBy (encoded_linear lin) required ha
    obtain ⟨L,hL,rfl⟩ := ha
    by_cases large : 4 ≤ L.card
    · exact List.mem_append_left _ (long L hL large)
    · have hsize := size L hL
      exact List.mem_append_right _ (mem_shortMasks (EFLFastCheck.short_of_card L (by omega)))
  obtain ⟨c,hc⟩ := subtype_pullback (colour _ (encoded_linear lin) (fun _ => cov))
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩

end EFL13M33Three
