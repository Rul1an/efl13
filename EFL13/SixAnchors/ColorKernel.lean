module
public import EFL13.TwoFivesTwoQuads.Kernel
@[expose] public section

namespace EFLSixAnchors
open EFLTree

/-- Compose two checked subtrees across a split on the presence of a line. -/
theorem colorSplit {F : Nat → Prop} (linear : Linear 13 F)
    {active : List Nat} (pivot : Nat) (cover : ∀ a, F a → a ∈ active)
    (yes : (∀ a, F a → a ∈ active.filter (keepWith 13 pivot)) → Colourable 13 13 F)
    (no : (∀ a, F a → a ∈ active.filter (fun y => y != pivot)) → Colourable 13 13 F) :
    Colourable 13 13 F := by
  by_cases hp : F pivot
  · apply yes
    intro a ha
    apply List.mem_filter.mpr
    refine ⟨cover a ha,?_⟩
    by_cases h : pivot = a
    · simp [keepWith,h]
    · simp [keepWith,linear _ _ hp ha h]
  · apply no
    intro a ha
    exact List.mem_filter.mpr ⟨cover a ha,by simp [show a ≠ pivot from fun eq => hp (eq ▸ ha)]⟩

end EFLSixAnchors
