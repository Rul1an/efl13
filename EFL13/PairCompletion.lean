module
public import EFL13.Geometry
@[expose] public section

namespace EFL13Completion
open Finset EFL13Geometry

/-- Precisely the two-point subsets missing from every original line. -/
def missing (F : Family) : Family :=
  (univ : Line).powersetCard 2 \ F.biUnion (fun L => L.powersetCard 2)

def completion (F : Family) : Family := F ∪ missing F

theorem mem_missing {F : Family} {p : Line} :
    p ∈ missing F ↔ p.card = 2 ∧ ∀ L ∈ F, ¬p ⊆ L := by
  constructor
  · intro hp
    obtain ⟨hall, hno⟩ := mem_sdiff.mp hp
    have size := (mem_powersetCard.mp hall).2
    exact ⟨size, fun L hL hs => hno (mem_biUnion.mpr ⟨L, hL, mem_powersetCard.mpr ⟨hs, size⟩⟩)⟩
  · rintro ⟨size, hno⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size⟩, ?_⟩
    intro hp
    obtain ⟨L, hL, hpair⟩ := mem_biUnion.mp hp
    exact hno L hL (mem_powersetCard.mp hpair).1

theorem subset_completion (F : Family) : F ⊆ completion F :=
  fun _ h => mem_union_left _ h

theorem length_completion {F : Family} (size : ∀ L ∈ F, 2 ≤ L.card) :
    ∀ L ∈ completion F, 2 ≤ L.card := by
  intro L h
  rcases mem_union.mp h with orig | added
  · exact size L orig
  · exact (mem_missing.mp added).1.ge

private theorem covers_pair {p L : Line} (size : p.card = 2)
    (overlap : 1 < (p ∩ L).card) : p ⊆ L := by
  have eq : p ∩ L = p := eq_of_subset_of_card_le inter_subset_left (by omega)
  calc p = p ∩ L := eq.symm
       _ ⊆ L := inter_subset_right

theorem linear_completion {F : Family} (linear : Linear F) : Linear (completion F) := by
  intro L hL M hM different
  rcases mem_union.mp hL with oldL | newL <;> rcases mem_union.mp hM with oldM | newM
  · exact linear L oldL M oldM different
  · by_contra! h
    rw [inter_comm] at h
    exact (mem_missing.mp newM).2 L oldL (covers_pair (mem_missing.mp newM).1 h)
  · by_contra! h
    exact (mem_missing.mp newL).2 M oldM (covers_pair (mem_missing.mp newL).1 h)
  · by_contra! h
    have hL2 := (mem_missing.mp newL).1
    have hM2 := (mem_missing.mp newM).1
    exact different (eq_of_subset_of_card_le (covers_pair hL2 h) (by omega))

theorem covers_completion (F : Family) : Covers (completion F) := by
  intro x y hxy
  by_cases hold : ∃ L ∈ F, x ∈ L ∧ y ∈ L
  · obtain ⟨L, hL, hx, hy⟩ := hold
    exact ⟨L, subset_completion F hL, hx, hy⟩
  · have size : ({x,y} : Line).card = 2 := by simp [hxy]
    have added : ({x,y} : Line) ∈ missing F := mem_missing.mpr ⟨size, by
      intro L hL hp
      exact hold ⟨L,hL,hp (by simp),hp (by simp)⟩⟩
    exact ⟨{x,y}, mem_union_right _ added, by simp, by simp⟩

/-- The palette and properness convention used by the rank-six and rank-seven proofs. -/
def Colorable (F : Family) : Prop :=
  ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
    (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M

theorem restrict {F G : Family} (sub : F ⊆ G) (h : Colorable G) : Colorable F := by
  obtain ⟨c, proper⟩ := h
  let inc : ↥F → ↥G := fun L => ⟨L.val,sub L.property⟩
  refine ⟨fun L => c (inc L), fun L M diff meet => proper _ _ ?_ meet⟩
  intro eq
  exact diff (Subtype.ext (congrArg (fun z : ↥G => z.val) eq))

theorem of_completion {F : Family} (h : Colorable (completion F)) : Colorable F :=
  restrict (subset_completion F) h

/-- The exact-geometry colouring obligation left by the completion reduction. -/
def ExactColorable : Prop :=
  ∀ F : Family, (∀ L ∈ F, 2 ≤ L.card) → Linear F → Covers F → Colorable F

theorem of_exact (sol : ExactColorable) (F : Family)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F) : Colorable F :=
  of_completion (sol _ (length_completion size) (linear_completion linear) (covers_completion F))

end EFL13Completion
