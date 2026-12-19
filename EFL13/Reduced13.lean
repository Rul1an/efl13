module
public import EFL13.Critical
public import EFL13.PairCompletion
@[expose] public section

namespace EFL13Reduced
open Finset EFL13Geometry EFL13Completion

/-- An induced witness in the intersection graph. Every line of size at least
three belongs to the witness. Distinct intersecting lines are its neighbours. -/
def Reduced (Q : Family) (d : ℕ) : Prop :=
  ∃ H ⊆ Q, (∀ a ∈ Q, 3 ≤ a.card → a ∈ H) ∧
    ∀ a ∈ H, d ≤ (EFLCritical.neighbors H a).card

/-- Original lines inject into the completion of any subfamily: keep a retained
line, and replace a discarded line by one of its pairs. Linearity prevents two
different original lines from receiving the same representative. -/
theorem le_completion_card {F H : Family} (sub : H ⊆ F)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F) : F.card ≤ (completion H).card := by
  classical
  have inside (L : ↥F) : ∃ K : ↥(completion H), K.val ⊆ L.val := by
    by_cases keep : L.val ∈ H
    · exact ⟨⟨L, subset_completion H keep⟩, Subset.rfl⟩
    obtain ⟨p,hp,pc⟩ := exists_subset_card_eq (size L L.property)
    have added : p ∈ missing H := mem_missing.mpr ⟨pc, by
      intro M hM shared
      have neq : L.val ≠ M := by rintro eq; exact keep (eq ▸ hM)
      have cap := linear L L.property M (sub hM) neq
      have lower := card_le_card (show p ⊆ L.val ∩ M from fun x hx =>
        mem_inter.mpr ⟨hp hx,shared hx⟩)
      omega⟩
    exact ⟨⟨p, mem_union_right _ added⟩,hp⟩
  let rep (L : ↥F) : ↥(completion H) := Classical.choose (inside L)
  have incl (L : ↥F) : (rep L).val ⊆ L.val := Classical.choose_spec (inside L)
  have repSize (L : ↥F) := length_completion (fun a ha => size a (sub ha)) _ (rep L).property
  have inject : Function.Injective rep := by
    intro L M eq
    by_contra ne
    have neq : L.val ≠ M.val := fun h => ne (Subtype.ext h)
    have cap := linear _ L.property _ M.property neq
    have lower := card_le_card (show (rep L).val ⊆ L.val ∩ M.val from fun x hx =>
      mem_inter.mpr ⟨incl L hx, incl M (eq ▸ hx)⟩)
    have := repSize L
    omega
  simpa using Fintype.card_le_of_injective rep inject

/-- Counterexample direction of Proposition 9 at order thirteen. The witness
actually has minimum degree thirteen, so it also meets the published threshold
twelve. The completed witness may gain lines. -/
theorem reduced_counterexample (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (bad : ¬ EFLCritical.Colorable F 13) :
    ∃ Q : Family, F.card ≤ Q.card ∧ (∀ L ∈ Q, 2 ≤ L.card) ∧
      Linear Q ∧ Covers Q ∧ Reduced Q 12 ∧ ¬ EFLCritical.Colorable Q 13 := by
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core F bad
  have included := subset_completion H
  refine ⟨completion H, le_completion_card sub size linear,
    length_completion (fun a ha => size a (sub ha)),
    linear_completion (fun L hL M hM => linear L (sub hL) M (sub hM)),
    covers_completion H, ⟨H, included, ?_, ?_⟩, ?_⟩
  · intro a ha large
    rcases mem_union.mp ha with old | added
    · exact old
    · have h := (mem_missing.mp added).1
      omega
  · intro a ha
    have := critical a ha
    omega
  · exact fun col => badH (EFLCritical.restrict included col)

/-- Convert the globally defined natural-colour map to the subtype convention
used in PairCompletion and the long-line theorems. -/
theorem to_subtype {F : Family} (col : EFLCritical.Colorable F 13) :
    EFL13Completion.Colorable F := by
  obtain ⟨c, bound, proper⟩ := col
  refine ⟨fun L => ⟨c L.val, bound _ L.property⟩, ?_⟩
  intro L M ne meet eq
  obtain ⟨x,hx,hy⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)

theorem from_subtype {F : Family} (col : EFL13Completion.Colorable F) :
    EFLCritical.Colorable F 13 := by
  classical
  obtain ⟨c, proper⟩ := col
  let color (L : Line) := if h : L ∈ F then (c ⟨L,h⟩).val else 0
  refine ⟨color, ?_, ?_⟩
  · intro a ha
    simp [color,ha]
  · intro a ha b hb ne meet eq
    obtain ⟨x,hx⟩ := meet
    apply proper ⟨a,ha⟩ ⟨b,hb⟩ (fun e => ne (congrArg Subtype.val e))
      ⟨x,mem_inter.mp hx⟩
    exact Fin.ext (by simpa [color,ha,hb] using eq)

/-- The outside-range statement is left as a hypothesis; this theorem does not
embed the proof logs of SAT 2023. The second hypothesis is the middle interval.
Both hypotheses are phrased in the palette convention of PairCompletion. -/
theorem exact_of_ranges
    (outer : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      Reduced Q 12 → (13 ≤ Q.card ∧ Q.card ≤ 32 ∨ 55 ≤ Q.card ∧ Q.card ≤ 78) →
      EFL13Completion.Colorable Q)
    (middle : ∀ Q : Family, (∀ a ∈ Q, 2 ≤ a.card) → Linear Q → Covers Q →
      33 ≤ Q.card → Q.card ≤ 54 → EFL13Completion.Colorable Q) :
    ExactColorable := by
  intro F size linear _
  apply to_subtype
  by_contra bad
  obtain ⟨Q, _, qsize, qlinear, qcover, reduced, qbad⟩ :=
    reduced_counterexample F size linear bad
  have min := EFLCritical.lt_card_of_bad Q qbad
  have deficit := weighted Q qsize qlinear qcover
  have max : Q.card ≤ 78 := by omega
  by_cases mid : 33 ≤ Q.card ∧ Q.card ≤ 54
  · exact qbad (from_subtype (middle Q qsize qlinear qcover mid.1 mid.2))
  · exact qbad (from_subtype (outer Q qsize qlinear qcover reduced (by omega)))

end EFL13Reduced
