module
public import EFL13.M33Three.Aliases
public import EFL13.M33Three.Root29.Physical
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFLMask Finset Aliases

/-- Turn the fixed mask interface into the geometric hypothesis used by point relabelling. -/
theorem geometric_core (S : Family) (ms : List Nat) (eq : S.image EFLMask.mask = ms.toFinset)
    (h : ∀ Q : Family, Linear Q → (∀ L ∈ Q, 2 ≤ L.card) → (∀ a ∈ ms, encoded Q a) →
      (∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ ms) → EFL13Completion.Colorable Q) :
    CoreSol S := by
  intro Q lin size req big
  apply h Q lin size
  · intro a ha
    obtain ⟨L,hL,rfl⟩ := mem_image.mp (eq.symm ▸ List.mem_toFinset.mpr ha)
    exact ⟨L,req hL,rfl⟩
  · intro L hL large
    exact List.mem_toFinset.mp (eq ▸ mem_image_of_mem EFLMask.mask (big L hL large))

theorem closed29 : CoreSol fixed29 :=
  geometric_core _ _ (by decide +kernel) EFLM33Root29.physical

theorem closed30 : CoreSol fixed30 := Aliases.root30 closed29

end EFL13M33Three
