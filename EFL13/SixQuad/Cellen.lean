module
public import EFL13.M20.Leeg15
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# Normalisatie van drie lijnen via Venn-cellen

Drie lijnen `A B C` op `Fin 13` delen de punten op in acht cellen (lidmaatschap van `A`, `B`, `C`).
Hebben twee drietallen dezelfde zeven getallen `|A|, |B|, |C|, |A∩B|, |A∩C|, |B∩C|, |A∩B∩C|`, dan
hebben ze dezelfde celgroottes (inclusie-exclusie, `omega`), en geeft `Equiv.ofFiberEquiv` een
puntpermutatie die het ene drietal op het andere afbeeldt. Algemeen; bruikbaar voor elke q.
-/

namespace EFLLeeg15
open Finset

/-- De Venn-cel van een punt. -/
def cel (A B C : Line) (x : P) : Bool × Bool × Bool := (decide (x ∈ A), decide (x ∈ B), decide (x ∈ C))

/-- Grootte van een cel. -/
def celCard (A B C : Line) (k : Bool × Bool × Bool) : Nat := (univ.filter (fun x => cel A B C x = k)).card

theorem perm_of_celCard {A B C A' B' C' : Line} (h : ∀ k, celCard A B C k = celCard A' B' C' k) :
    ∃ σ : Equiv.Perm P, A.map σ.toEmbedding = A' ∧ B.map σ.toEmbedding = B' ∧
      C.map σ.toEmbedding = C' := by
  let e : ∀ k, {x // cel A B C x = k} ≃ {x // cel A' B' C' x = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h k)
  let σ : Equiv.Perm P := Equiv.ofFiberEquiv e
  have hσ : ∀ x, cel A' B' C' (σ x) = cel A B C x := fun x => Equiv.ofFiberEquiv_map e x
  have key : ∀ y, cel A' B' C' y = cel A B C (σ.symm y) := by
    intro y; rw [← hσ, Equiv.apply_symm_apply]
  refine ⟨σ, ?_, ?_, ?_⟩ <;> ext y <;> rw [mem_map_equiv] <;> have := key y <;>
    simp only [cel, Prod.mk.injEq, decide_eq_decide] at this
  · exact this.1.symm
  · exact this.2.1.symm
  · exact this.2.2.symm

/-- Een lijn die door haar cellen wordt beschreven, heeft als grootte de som van die cellen. -/
theorem card_via_cells (A B C s : Line) (q : Bool × Bool × Bool → Bool)
    (hs : ∀ x, x ∈ s ↔ q (cel A B C x) = true) :
    s.card = ∑ k ∈ univ.filter (fun k => q k = true), celCard A B C k := by
  rw [card_eq_sum_card_fiberwise (f := cel A B C) (t := univ.filter (fun k => q k = true))
    (fun x hx => mem_coe.mpr (by rw [mem_filter]; exact ⟨mem_univ _, (hs x).mp (mem_coe.mp hx)⟩))]
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_filter] at hk
  unfold celCard
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨(hs x).mpr (by rw [h]; exact hk.2), h⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Inclusie-exclusie in de vorm die `omega` gebruikt: de zeven getallen en 13 bepalen de acht cellen. -/
theorem cel_vergelijkingen (A B C : Line) :
    (A ∩ B ∩ C).card = celCard A B C (true, true, true) ∧
    (A ∩ B).card = celCard A B C (true, true, true) + celCard A B C (true, true, false) ∧
    (A ∩ C).card = celCard A B C (true, true, true) + celCard A B C (true, false, true) ∧
    (B ∩ C).card = celCard A B C (true, true, true) + celCard A B C (false, true, true) ∧
    A.card = celCard A B C (true, true, true) + celCard A B C (true, true, false) +
      celCard A B C (true, false, true) + celCard A B C (true, false, false) ∧
    B.card = celCard A B C (true, true, true) + celCard A B C (true, true, false) +
      celCard A B C (false, true, true) + celCard A B C (false, true, false) ∧
    C.card = celCard A B C (true, true, true) + celCard A B C (true, false, true) +
      celCard A B C (false, true, true) + celCard A B C (false, false, true) ∧
    13 = celCard A B C (true, true, true) + celCard A B C (true, true, false) +
      celCard A B C (true, false, true) + celCard A B C (true, false, false) +
      celCard A B C (false, true, true) + celCard A B C (false, true, false) +
      celCard A B C (false, false, true) + celCard A B C (false, false, false) := by
  have e := fun (s : Line) (q : Bool × Bool × Bool → Bool) (hs : ∀ x, x ∈ s ↔ q (cel A B C x) = true) =>
    card_via_cells A B C s q hs
  have hU : (univ : Line).card = 13 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e (A ∩ B ∩ C) (fun k => k.1 && k.2.1 && k.2.2) (by intro x; simp [cel, and_assoc])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e (A ∩ B) (fun k => k.1 && k.2.1) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e (A ∩ C) (fun k => k.1 && k.2.2) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e (B ∩ C) (fun k => k.2.1 && k.2.2) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e A (fun k => k.1) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e B (fun k => k.2.1) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [e C (fun k => k.2.2) (by intro x; simp [cel])]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega
  · rw [← hU, e univ (fun _ => true) (by intro x; simp)]
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> omega

end EFLLeeg15
