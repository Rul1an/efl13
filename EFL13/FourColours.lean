module
public import Mathlib.Tactic.FinCases
public import EFL13.FourCells
public import EFL13.Spiegel
public import EFL13.PairColour
@[expose] public section

namespace EFLFour

/-- A concrete certificate consists of a reflection on each model line and distinct centres. -/
def ValidCentres (S : Fin 4 → EFLPairs.Line 13) (c : Fin 4 → Fin 13) : Prop :=
  (∀ i, EFLReflection.Reflects id (S i) (c i)) ∧ Function.Injective c

instance (S : Fin 4 → EFLPairs.Line 13) (c : Fin 4 → Fin 13) : Decidable (ValidCentres S c) := by
  unfold ValidCentres EFLReflection.Reflects Function.Injective
  infer_instance

/-- The selected index is used only on long lines. Repeated names cause no ambiguity:
selecting the same index on two lines implies the lines are equal. -/
theorem four_coloured_of_membership (F : EFLPairs.Family 13) (A S : Fin 4 → EFLPairs.Line 13)
    (c : Fin 4 → Fin 13) (e : Fin 13 ≃ Fin 13)
    (matched : ∀ i x, e x ∈ S i ↔ x ∈ A i) (cert : ValidCentres S c)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) :
    ∃ k, EFLPairs.Proper F k := by
  classical
  let idx (L : EFLPairs.Line 13) : Fin 4 := if h : ∃ i, A i = L then h.choose else 0
  have named {L : EFLPairs.Line 13} (h : ∃ i, A i = L) : A (idx L) = L := by
    simpa only [idx, dite_eq_left h] using h.choose_spec
  let centre (L : EFLPairs.Line 13) := c (idx L)
  refine ⟨EFLReflection.color e centre, EFLReflection.proper_of_reflections F e e.injective centre size linear ?_ ?_⟩
  · intro L member long x hx
    have line := named (cover L member long)
    have matching (p : Fin 13) : e p ∈ S (idx L) ↔ p ∈ L := by
      simpa only [line] using matched (idx L) p
    obtain ⟨y,hy,partner⟩ := cert.1 (idx L) (e x) ((matching x).mpr hx)
    exact ⟨e.symm y,(matching _).mp (by simpa using hy),by simpa [centre] using partner⟩
  · intro L lf M mf ll mm x _ _ fixL fixM
    have eq : centre L = centre M := (sub_eq_iff_eq_add.mp fixL).trans (sub_eq_iff_eq_add.mp fixM).symm
    exact (named (cover L lf ll)).symm.trans ((congrArg A (cert.2 eq)).trans (named (cover M mf mm)))

/-- A permutation preserving the four membership bits supplies all four membership equivalences. -/
theorem four_coloured (F : EFLPairs.Family 13) (A S : Fin 4 → EFLPairs.Line 13)
    (c : Fin 4 → Fin 13) (e : Fin 13 ≃ Fin 13)
    (matched : ∀ x, kind (S 0) (S 1) (S 2) (S 3) (e x) = kind (A 0) (A 1) (A 2) (A 3) x)
    (cert : ValidCentres S c) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) :
    ∃ k, EFLPairs.Proper F k := by
  apply four_coloured_of_membership F A S c e _ cert size linear cover
  intro i x
  have h := mem_of_kind_eq (S 0) (S 1) (S 2) (S 3) (A 0) (A 1) (A 2) (A 3) (e x) x (matched x)
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

end EFLFour
