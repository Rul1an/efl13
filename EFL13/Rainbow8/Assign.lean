module
public import EFL13.Rainbow8.Five
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace EFLRainbow8
open Finset

/-- Within each missing shade, distinct exterior vertices receive distinct free anchors. -/
theorem assign {X A S : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Nonempty A] [DecidableEq S] (uncovered : Finset X) (missing : X → S) (free : S → Finset A)
    (room : ∀ s, (uncovered.filter (fun x => missing x = s)).card ≤ (free s).card)
    :
    ∃ choice : X → A, (∀ x ∈ uncovered, choice x ∈ free (missing x)) ∧
      ∀ x ∈ uncovered, ∀ y ∈ uncovered, missing x = missing y → choice x = choice y → x = y := by
  classical
  let group (s : S) := uncovered.filter fun x => missing x = s
  have em (s : S) : Nonempty (↥(group s) ↪ ↥(free s)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa only [Fintype.card_coe] using room s)
  let pick (s : S) := (em s).some
  let get (s : S) (x : X) := if h : x ∈ group s then (pick s ⟨x,h⟩).val else Classical.arbitrary A
  refine ⟨fun x => get (missing x) x,?_,?_⟩
  · intro x hx
    have mem : x ∈ group (missing x) := mem_filter.mpr ⟨hx,rfl⟩
    simpa only [get,dite_eq_left mem] using (pick (missing x) ⟨x,mem⟩).property
  · intro x hx y hy hs same
    change get (missing x) x = get (missing y) y at same
    rw [← hs] at same
    have left : x ∈ group (missing x) := mem_filter.mpr ⟨hx,rfl⟩
    have right : y ∈ group (missing x) := mem_filter.mpr ⟨hy,hs.symm⟩
    have eq : pick (missing x) ⟨x,left⟩ = pick (missing x) ⟨y,right⟩ :=
      Subtype.ext (by simpa only [get,dite_eq_left left,dite_eq_left right] using same)
    exact congrArg Subtype.val ((pick _).injective eq)

/-- A colour class on eight points occupies e disjoint pairs, hence misses 8 − 2e points.
    It prevents at most e of the five anchors from receiving its colour. -/
theorem room_of_sizes {uncovered missing free used e : Nat} (u : uncovered ≤ 3)
    (m : uncovered ≤ missing) (ends : missing+2*e=8) (one : used ≤ e)
    (five : free+used=5) : uncovered ≤ free := by omega
end EFLRainbow8
