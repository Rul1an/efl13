module
public import EFL13.M20.Leeg15
@[expose] public section

/-!
# Dubbeltelling: Σ_L |L|(|L|-1) = 156, en het aantal paarlijnen in het profiel

In een lineaire ruimte op 13 punten die alle paren dekt geldt Σ_x Σ_{L∋x} (|L|-1) = 13·12, dus
Σ_L |L|(|L|-1) = 156. Met lijnen van twee tot vijf punten, één vijf, vijf quads en m = 20 lijnen
(of twaalf triples) volgt: precies twee paarlijnen.
-/

namespace EFLLeeg15
open Finset

/-- Lineair en dekkend, zonder de eis op het aantal paarlijnen. -/
structure Lineair (Q : Finset Line) : Prop where
  size : ∀ L ∈ Q, 2 ≤ L.card
  linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1
  cover : ∀ x y : P, x ≠ y → ∃ L ∈ Q, x ∈ L ∧ y ∈ L

variable {Q : Finset Line}

/-- Twee punten liggen op hoogstens één lijn. -/
theorem uniekL (h : Lineair Q) {L M : Line} (hL : L ∈ Q) (hM : M ∈ Q) {x y : P} (hxy : x ≠ y)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) : L = M := by
  by_contra hne
  have := h.linear L hL M hM hne
  have hsub : ({x, y} : Finset P) ⊆ L ∩ M := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hxL, hxM⟩
    · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hyL, hyM⟩
  have := card_le_card hsub
  rw [card_pair hxy] at this
  omega

/-- Puntgraad: de lijnen door `x` verdelen de twaalf andere punten. -/
theorem graadL (h : Lineair Q) (x : P) :
    ∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1) = 12 := by
  have hU : (Q.filter (fun L => x ∈ L)).biUnion (fun L => L.erase x) = univ.erase x := by
    ext y
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨L, ⟨_, _⟩, hyx, _⟩
      exact hyx
    · intro hyx
      obtain ⟨L, hL, hx, hy⟩ := h.cover x y (Ne.symm hyx)
      exact ⟨L, ⟨hL, hx⟩, hyx, hy⟩
  have hD : ((Q.filter (fun L => x ∈ L)) : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
    intro L hL M hM hne
    simp only [coe_filter, Set.mem_ofPred_eq] at hL hM
    rw [Function.onFun, disjoint_left]
    intro y hyL hyM
    rw [mem_erase] at hyL hyM
    exact hne (uniekL h hL.1 hM.1 (Ne.symm hyL.1) hL.2 hyL.2 hM.2 hyM.2)
  have hc := card_biUnion hD
  rw [hU, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc
  have hs : ∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1) =
      ∑ L ∈ Q.filter (fun L => x ∈ L), (L.erase x).card := by
    refine sum_congr rfl ?_
    intro L hL
    rw [mem_filter] at hL
    rw [card_erase_of_mem hL.2]
  rw [hs, ← hc]

/-- Dubbeltelling: Σ_L |L|(|L|-1) = 156. -/
theorem dubbeltelling (h : Lineair Q) : ∑ L ∈ Q, L.card * (L.card - 1) = 156 := by
  have e : ∑ x : P, ∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1) = 156 := by
    simp only [graadL h]; simp
  rw [← e]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro L _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const]
  simp

/-- In het profiel (lijnen 2..5, één vijf, vijf quads) en m = 20 zijn er precies twee paarlijnen. -/
theorem twee_paren {Q : Finset Line} (h : Lineair Q) (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (h5 : (Q.filter (fun L => L.card = 5)).card = 1)
    (h4 : (Q.filter (fun L => L.card = 4)).card = 5)
    (hm : Q.card = 20 ∨ (Q.filter (fun L => L.card = 3)).card = 12) :
    (Q.filter (fun L => L.card = 2)).card = 2 := by
  have hd := dubbeltelling h
  have split : ∀ (g : Nat → Nat), ∑ L ∈ Q, g L.card =
      (Q.filter (fun L => L.card = 2)).card * g 2 + (Q.filter (fun L => L.card = 3)).card * g 3 +
      (Q.filter (fun L => L.card = 4)).card * g 4 + (Q.filter (fun L => L.card = 5)).card * g 5 := by
    intro g
    have : ∀ L ∈ Q, g L.card = (if L.card = 2 then g 2 else 0) + (if L.card = 3 then g 3 else 0) +
        (if L.card = 4 then g 4 else 0) + (if L.card = 5 then g 5 else 0) := by
      intro L hL
      have h2 := h.size L hL; have h5 := le5 L hL
      interval_cases L.card <;> simp
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const,
      sum_const]
    simp
  have hc := split (fun c => c * (c - 1))
  have hn := split (fun _ => 1)
  simp only [mul_one] at hn
  rw [card_eq_sum_ones] at hm
  rw [hd, h5, h4] at hc
  rw [h5, h4] at hn
  omega

end EFLLeeg15
