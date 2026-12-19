module
public import EFL13.R6.Invariantie
@[expose] public section

namespace EFL13Geometry
open EFL13R6Brug EFL13RankSixCatalogue

/-- All point relabellings of Claude's four checked representatives from outer space 20. -/
def knownC7Space (Q : Family) : Prop :=
  ∃ d ∈ reps20, ∃ σ : Equiv.Perm (Fin 13), Q = permFamily σ (fam d)

theorem color_of_known_c7 {Q : Family} (known : knownC7Space Q) :
    EFL13Completion.Colorable Q := by
  obtain ⟨d,hd,σ,rfl⟩ := known
  exact colorable_permFamily σ (reps_colorable d hd)

theorem c7_rep0_reaches_branch : knownC7Space (fam rep0) := by
  refine ⟨rep0, by simp [reps20],Equiv.refl _,?_⟩
  ext L
  simp [permFamily]

/-- The selected six-line and labelling put the exterior in the original census
space 20. Completeness of the representative list is a theorem. -/
def censusC7Space20 (Q : Family) : Prop :=
  ∃ L ∈ Q, ∃ σ : Equiv.Perm (Fin 13), L.map σ.toEmbedding = Lfix ∧
    OuterIs (permFamily σ Q) S20 ∧ EFL13R6Inv.C7at Q L

theorem c7_census_in_orbits {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : censusC7Space20 Q) : knownC7Space Q := by
  obtain ⟨L,hl,σ,anchor,outer,c7⟩ := h
  obtain ⟨d,mem,τ,relab,_⟩ := EFL13R6Inv.r20c7_orig ⟨size,linear,cover⟩ hl c7 σ anchor outer
  exact ⟨d,mem,τ,relab⟩

end EFL13Geometry
