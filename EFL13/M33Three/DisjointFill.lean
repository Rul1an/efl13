module
public import EFL13.M33Three.ExtraPalettePairs
@[expose] public section

namespace EFL13M33Three.Padding
open Finset
variable {α : Type} [DecidableEq α]

/-- Every old triple blocks at most one member of a disjoint reserve. -/
theorem fresh {R D : Finset (Finset α)}
    (sep : ∀ X ∈ R, ∀ Y ∈ R, X ≠ Y → Disjoint X Y)
    (small : ∀ L ∈ D, L.card ≤ 3) (lt : D.card < R.card) :
    ∃ X ∈ R, ∀ L ∈ D, (X ∩ L).card ≤ 1 := by
  by_contra! h
  choose! f hf high using h
  apply (not_le_of_gt lt)
  apply card_le_card_of_injOn f
  · exact fun _ hx => hf _ hx
  intro X hx Y hy e
  by_contra ne
  have dis : Disjoint (X ∩ f X) (Y ∩ f X) :=
    (sep X hx Y hy ne).mono (inter_subset_left) (inter_subset_left)
  have size : ((X ∩ f X) ∪ (Y ∩ f X)).card ≤ (f X).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at size
  have p := high X hx
  have q := high Y hy
  rw [← e] at q
  have := small (f X) (hf X hx)
  omega

/-- Extend an allowed packing to the requested size. No new line is added
to the family being coloured. This is only for upper-envelope checkers. -/
theorem pad {R U D : Finset (Finset α)} {k : ℕ}
    (sep : ∀ X ∈ R, ∀ Y ∈ R, X ≠ Y → Disjoint X Y)
    (big : ∀ X ∈ R, 2 ≤ X.card) (many : k ≤ R.card)
    (allow : R ⊆ U) (small : ∀ L ∈ U, L.card ≤ 3)
    (sub : D ⊆ U) (lin : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → (X ∩ Y).card ≤ 1)
    (le : D.card ≤ k) :
    ∃ E, D ⊆ E ∧ E ⊆ U ∧ E.card = k ∧
      ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → (X ∩ Y).card ≤ 1 := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨D,Subset.rfl,sub,rfl,lin⟩
  | succ k _ ih =>
    obtain ⟨E,de,eu,n,good⟩ := ih (by omega)
    obtain ⟨X,hx,ok⟩ := fresh (D := E) sep (fun L l => small L (eu l)) (by omega)
    have new : X ∉ E := by
      intro m
      have := ok X m
      rw [inter_self] at this
      exact (by have := big X hx; omega)
    refine ⟨insert X E,de.trans (subset_insert _ _),insert_subset (allow hx) eu,
      by rw [card_insert_of_notMem new,n],?_⟩
    intro A a B b ne
    rcases mem_insert.mp a with rfl|ha <;> rcases mem_insert.mp b with rfl|hb
    · exact (ne rfl).elim
    · exact ok B hb
    · rw [inter_comm]; exact ok A ha
    · exact good A ha B hb ne

end EFL13M33Three.Padding
