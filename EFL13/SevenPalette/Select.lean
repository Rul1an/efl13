module
public import EFL13.SevenPalette.Check
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

open scoped BigOperators
namespace EFLSeven
open Finset EFLRainbow8

theorem select {B cs : List Nat} (good : Good B cs) (D : Finset Nat)
    (small : D.card ≤ 3) (edgesOnly : ∀ e ∈ D, e ∈ edges) :
    ∃ c ∈ cs, proper c ∧ star c [3,12,48,192] ∧ star c B ∧
      (∀ e ∈ [3,12,48,192] ++ B, color c e ≠ 0) ∧ (∀ e ∈ D, color c e ≠ 0) := by
  obtain ⟨nd,len,ok,one⟩ := good
  let blocked (e : Nat) := (cs.filter fun c => color c e = 0).toFinset
  have cap (e) (m : e ∈ D) : (blocked e).card ≤ 1 :=
    (List.toFinset_card_le _).trans (one e (edgesOnly e m))
  have bound : (D.biUnion blocked).card ≤ 3 := calc
    _ ≤ ∑ e ∈ D, (blocked e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ D, 1 := sum_le_sum cap
    _ = D.card := by simp
    _ ≤ 3 := small
  have notSub : ¬ cs.toFinset ⊆ D.biUnion blocked := by
    intro inc
    have le := (card_le_card inc).trans bound
    rw [List.toFinset_card_of_nodup nd,len] at le
    omega
  obtain ⟨c,h,free⟩ := not_subset.mp notSub
  have mem := List.mem_toFinset.mp h
  obtain ⟨p,a,b,nz⟩ := ok c mem
  refine ⟨c,mem,p,a,b,nz,?_⟩
  intro e he zero
  exact free (mem_biUnion.mpr ⟨e,he,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,by simp [zero]⟩)⟩)
end EFLSeven
