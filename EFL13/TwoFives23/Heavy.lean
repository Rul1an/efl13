module
public import EFL13.TwoFivesOneQuad.Coverage
public import EFL13.M20.Telling
@[expose] public section

namespace EFLTwoFivesM23
open Finset EFL13Geometry

def long (Q : Family) : Family := Q.filter (4 ≤ ·.card)
def star (Q : Family) (x : Fin 13) : Family := Q.filter (x ∈ ·)
def score (S : Family) (L : Line) : ℕ := ∑ x ∈ L, (star S x).card
def heavy (Q : Family) : Family := Q.filter (fun L => L.card = 3 ∧ score (long Q) L ≤ 2)

def model (i : Fin 6) : Family :=
  ((EFLTwoFivesOneQuad.cores i).map EFLSK.maskSet).toFinset

namespace EflAux0372
def pairsOf (L : Line) : Family := L.powersetCard 2

def charge (i : Fin 6) (p : Line) : ℕ :=
  if i = 2 then
    if p = {11,12} then 2
    else if (p ∩ {11,12}).card = 1 ∧
        (p ∩ {1,2,3,6,7,8,9,10}).card = 1 then 1 else 0
  else if (i = 0 ∨ i = 3 ∨ i = 4) ∧ 12 ∈ p then 1 else 0

end EflAux0372
open EflAux0372 (pairsOf charge)
def budget (i : Fin 6) : ℕ := ∑ p ∈ pairsOf (univ : Line), charge i p

private def obligations (i : Fin 6) : Prop :=
  ∀ L ∈ (univ : Line).powersetCard 3, score (model i) L ≤ 2 →
    (∀ M ∈ model i, (L ∩ M).card ≤ 1) → 2 ≤ ∑ p ∈ pairsOf L, charge i p

-- Traverse the actual 286 triples and the actual three long lines.
private def fails (i : Fin 6) (L : Line) : Bool :=
  decide (score (model i) L ≤ 2) &&
    decide ((model i).filter (fun M => 1 < (L ∩ M).card) = ∅) &&
    decide ((∑ p ∈ pairsOf L, charge i p) < 2)

private def badTriples (i : Fin 6) :=
  ((univ : Line).powersetCard 3).filter (fun L => fails i L = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : (i : Fin 6) → badTriples i = ∅
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel

private theorem obligations_checked (i : Fin 6) : obligations i := by
  intro L hL low compatible
  by_contra! h
  have hc : (model i).filter (fun M => 1 < (L ∩ M).card) = ∅ :=
    filter_eq_empty_iff.mpr (fun {M} hm => Nat.not_lt_of_ge (compatible M hm))
  have mem : L ∈ badTriples i := mem_filter.mpr ⟨hL,by simp [fails,low,hc,h]⟩
  rw [table] at mem
  exact notMem_empty _ mem

theorem budget_eighteen (i : Fin 6) : budget i ≤ 18 := by
  revert i
  decide +kernel

theorem model_card (i : Fin 6) : (model i).card = 3 := by
  revert i
  decide +kernel

theorem heavy_bound {Q : Family} (lin : Linear Q) (i : Fin 6) (shape : long Q = model i) :
    (heavy Q).card ≤ 9 := by
  have two_each (L : Line) (hL : L ∈ heavy Q) : 2 ≤ ∑ p ∈ pairsOf L, charge i p := by
    obtain ⟨hl,three,low⟩ := mem_filter.mp hL
    rw [shape] at low
    apply obligations_checked i L (mem_powersetCard.mpr ⟨subset_univ L,three⟩) low
    intro M hM
    obtain ⟨hm,longM⟩ := mem_filter.mp (shape.symm ▸ hM)
    exact lin L hl M hm (fun e => by rw [← e,three] at longM; omega)
  have pd : ((heavy Q : Family) : Set Line).PairwiseDisjoint pairsOf := by
    intro L hL M hM ne
    apply disjoint_left.mpr
    intro p hl hm
    obtain ⟨pl,p2⟩ := mem_powersetCard.mp hl
    have pm := (mem_powersetCard.mp hm).1
    have b := card_le_card (show p ⊆ L ∩ M from fun x hx => mem_inter.mpr ⟨pl hx,pm hx⟩)
    have small := lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne
    omega
  have inc : (heavy Q).biUnion pairsOf ⊆ pairsOf (univ : Line) := by
    intro p hp
    obtain ⟨L,_,h⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ p,(mem_powersetCard.mp h).2⟩
  have h := sum_le_sum two_each
  have up := sum_le_sum_of_subset inc (f := charge i)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← sum_biUnion pd] at h
  have b := budget_eighteen i
  change _ ≤ budget i at up
  omega

end EFLTwoFivesM23
