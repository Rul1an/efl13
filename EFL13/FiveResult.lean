module
public import EFL13.FiveTable
public import EFL13.TwoAnchors
public import EFL13.TwoDeficit
@[expose] public section

namespace EFL68
open Finset
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (excess excess_count longLines)

abbrev Family := EFLPairs.Family 13

theorem five_triples (F : Family) (A : Anchors) (inj : Function.Injective A)
    (big : ∀ i, A i ∈ F ∧ (A i).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (others : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) : ∃ c, EFLPairs.Proper F c := by
  have meet : LinearAnchors A := fun i j ne =>
    linear _ (big i).1 _ (big j).1 (fun eq => ne (inj eq))
  have card : ∀ i, (A i).card = 3 := fun i => (big i).2
  obtain ⟨row,hr,eq⟩ := sharedSet_in_patterns A meet card
  obtain ⟨m,hm,modelPattern⟩ := model_of_pattern row hr
  have cells : sharedSet A = sharedSet m.lines :=
    eq.symm.trans ((congrArg List.toFinset modelPattern.symm).trans (observed_eq m.lines))
  exact coloured_of_model F A m hm
    (equal_signature (fun j => (card j).trans (hm.1 j).symm) meet hm.2.1 cells)
    size linear others

private theorem cap_five (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 68) :
    ∀ L ∈ F, L.card ≤ 5 := by
  intro L hl
  have total := excess_count F size linear cover
  have term : excess L ≤ ∑ a ∈ F, excess a := single_le_sum (f := excess) (by intros; omega) hl
  by_contra! h
  have large := Nat.choose_le_choose 2 (show 6 ≤ L.card by omega)
  change 15 ≤ L.card.choose 2 at large
  change L.card.choose 2 - 1 ≤ ∑ a ∈ F, excess a at term
  omega

private theorem short_budget (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 68) :
    2*count F 3 + 5*count F 4 + 9*count F 5 = 10 := by
  have total := EFL13Geometry.weighted F size linear cover
  simp only [EFL13Profiles.weight, EFL13Profiles.costs, EFL13Geometry.counts] at total
  have cap := cap_five F size linear cover m
  have zero (k : ℕ) (large : 6 ≤ k) : count F k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L hl
    obtain ⟨hl,eq⟩ := mem_filter.mp hl
    have := cap L hl
    omega
  simp only [zero 6 (by decide),zero 7 (by decide),zero 8 (by decide),zero 9 (by decide),
    zero 10 (by decide),zero 11 (by decide),zero 12 (by decide),zero 13 (by decide),
    Nat.mul_zero,Nat.add_zero] at total
  omega

private theorem no_length {F : Family} {L : Line} {k : ℕ}
    (empty : count F k = 0) (hl : L ∈ F) : L.card ≠ k := by
  intro eq
  have pos : 0 < (F.filter fun x => x.card = k).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,eq⟩⟩
  change (F.filter fun x => x.card = k).card = 0 at empty
  omega

/-- All complete linear spaces with thirteen points and 68 lines admit a 13-colouring. -/
theorem color_68 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 68) : ∃ c, EFLPairs.Proper F c := by
  have cap := cap_five F size linear cover m
  have budget := short_budget F size linear cover m
  have five : count F 5 = 0 := by
    rcases (show count F 5 = 0 ∨ count F 5 = 1 by omega) with none | one
    · exact none
    · rw [one] at budget
      have quad : count F 4 = 0 := by omega
      rw [quad] at budget
      omega
  have profiles : count F 4 = 2 ∨ count F 4 = 0 := by omega
  rcases profiles with quad | quad
  · have triple : count F 3 = 0 := by omega
    apply EFLIntervals.at_most_two F size linear
    have eq : longLines F = F.filter (fun L => L.card = 4) := by
      ext L
      simp only [longLines,mem_filter]
      refine ⟨fun ⟨hf,big⟩ => ⟨hf,?_⟩,fun ⟨hf,eq⟩ => ⟨hf,by omega⟩⟩
      have hi := cap L hf
      have ne3 := no_length triple hf
      have ne5 := no_length five hf
      omega
    change (longLines F).card ≤ 2
    rw [eq]
    exact quad.le
  · have triple : count F 3 = 5 := by omega
    let T := F.filter fun L => L.card = 3
    have hcard : Fintype.card T = 5 := (Fintype.card_coe T).trans triple
    let e := (Fintype.equivFinOfCardEq hcard).symm
    let A (i : Anchor) : Line := (e i).val
    apply five_triples F A (Subtype.val_injective.comp e.injective)
      (fun i => mem_filter.mp (e i).property) size linear
    intro L hl big
    have hi := cap L hl
    have ne4 := no_length quad hl
    have ne5 := no_length five hl
    have inside : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
    obtain ⟨i,eq⟩ := e.surjective ⟨L,inside⟩
    exact ⟨i,congrArg Subtype.val eq⟩

end EFL68
