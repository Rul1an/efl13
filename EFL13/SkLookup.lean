module
public import EFL13.SkNFData
public import EFL13.SkNF1
public import EFL13.SkNF2
public import EFL13.SkNF3
public import EFL13.SkNF4
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-! The finite part of the normal form for two fives and four quads: every pair of further
quads compatible with `F1, F2, K1, K2` has a checked certificate. -/
namespace EFLSK
open Finset

/-- The fives `{0,1,2,3,4}`, `{0,5,6,7,8}` and the quads `{1,5,9,10}`, `{2,6,9,11}`. -/
def F1 : Finset (Fin 13) := maskSet 31
def F2 : Finset (Fin 13) := maskSet 481
def K1 : Finset (Fin 13) := maskSet 1570
def K2 : Finset (Fin 13) := maskSet 2628

theorem base_lines : F1 = {0, 1, 2, 3, 4} ∧ F2 = {0, 5, 6, 7, 8} ∧ K1 = {1, 5, 9, 10} ∧
    K2 = {2, 6, 9, 11} := by decide

theorem nfBase_map : nfBase.map maskSet = [F1, F2, K1, K2] := rfl

def nfCerts : List Cert := nfCerts1 ++ nfCerts2 ++ nfCerts3 ++ nfCerts4

theorem nfCerts_check : ∀ c ∈ nfCerts, c.Check := by
  intro c hc
  simp only [nfCerts, List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  exacts [nfCerts1_check c h, nfCerts2_check c h, nfCerts3_check c h, nfCerts4_check c h]

theorem cand_cover : ∀ X ∈ (univ : Finset (Fin 13)).powersetCard 4, (X ∩ F1).card ≤ 1 →
    (X ∩ F2).card ≤ 1 → (X ∩ K1).card ≤ 1 → (X ∩ K2).card ≤ 1 → ∃ m ∈ nfCand, maskSet m = X := by
  decide +kernel

/-- Every quad compatible with the base is one of the 29 candidates. -/
theorem cand_of_quad {X : Finset (Fin 13)} (cX : X.card = 4) (h1 : (X ∩ F1).card ≤ 1)
    (h2 : (X ∩ F2).card ≤ 1) (h3 : (X ∩ K1).card ≤ 1) (h4 : (X ∩ K2).card ≤ 1) :
    ∃ m ∈ nfCand, maskSet m = X :=
  cand_cover X (mem_powersetCard.mpr ⟨subset_univ X, cX⟩) h1 h2 h3 h4

theorem lookup : ∀ m ∈ nfCand, ∀ m' ∈ nfCand, (maskSet m ∩ maskSet m').card ≤ 1 → m ≠ m' →
    ∃ c ∈ nfCerts, c.skel = nfBase ++ [m, m'] ∨ c.skel = nfBase ++ [m', m] := by
  decide +kernel

end EFLSK

