module
public import EFL13.SixAnchors.DomainBase
@[expose] public section

namespace EFLFiveAnchors

/-- Keep the five fixed quads and remove any other four-point line. -/
def domainWithoutOtherQuads (core : List Nat) : List Nat :=
  (EFLSixAnchors.domainCandidates core).filter
    (fun a => core.contains a || decide (EFLTree.overlap 13 a a ≠ 4))

def domainWithoutOtherQuadsOK (core active : List Nat) : Bool :=
  (domainWithoutOtherQuads core).all (fun a => active.contains a)

theorem domainWithoutOtherQuadsCover {core active : List Nat}
    (verified : domainWithoutOtherQuadsOK core active = true)
    (F : Nat → Prop) (lin : EFLTree.Linear 13 F) (fixed : ∀ a ∈ core, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core) :
    ∀ a, F a → a ∈ active := by
  intro a ha
  have candidate := EFLSixAnchors.domainCandidates_complete core F lin fixed sizes a ha
  have kept : a ∈ domainWithoutOtherQuads core := by
    refine List.mem_filter.mpr ⟨candidate,?_⟩
    by_cases h : EFLTree.overlap 13 a a = 4
    · simp [onlyCoreQuads a ha h]
    · simp [h]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp verified a kept)

end EFLFiveAnchors
