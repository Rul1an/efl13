module
public import EFL13.M33Three.ProfileTwo36List
@[expose] public section

namespace EFLNextDec10.TwoCut
open EFL13Geometry EFL13Completion Finset

abbrev Row := Nat × Nat × Nat × Nat × Nat
def row (Q : Family) : Row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
def keep (n : Nat) (r : Row) : Bool :=
  !(decide (r.1 ≤ n) && r.2.2.2.1 == 2 && r.2.2.2.2 == 0)
def rest (n : Nat) (rs : List Row) := rs.filter (keep n)
def through (n : Nat) : Prop :=
  ∀ {Q : Family}, (∀ L ∈ Q, 2 ≤ L.card) → (∀ L ∈ Q, L.card ≤ 4) →
    Linear Q → Covers Q → Q.card ≤ n → count Q 4 = 2 → Colorable Q

/-- Preserve any extra hypotheses already proved for the outstanding rows. -/
theorem step {n : Nat} {rs : List Row} (sol : through n)
    {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (mem : row Q ∈ rs) :
    Colorable Q ∨ row Q ∈ rest n rs := by
  by_cases h : Q.card ≤ n ∧ count Q 4 = 2 ∧ count Q 5 = 0
  · left
    apply sol sz _ lin cov h.1 h.2.1
    intro L hl
    have top := cap L hl
    by_contra! hi
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,by omega⟩⟩
    omega
  · right
    apply List.mem_filter.mpr
    refine ⟨mem, ?_⟩
    simp [keep,row]
    grind

def other := afterTwo36.erase (58,48,10,0,0)
set_option maxRecDepth 8192 in
set_option maxSynthPendingDepth 64 in
theorem first : rest 38 afterTwo36 = afterTwo36.erase (38,21,15,2,0) ∧
    (rest 38 afterTwo36).length = 54 ∧ (rest 38 afterTwo36).Nodup ∧
    rest 38 other = other.erase (38,21,15,2,0) ∧ (rest 38 other).length = 53 ∧
    (rest 38 other).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
theorem counts : [38,40,42,44,46,48,50,52,54,56].map
    (fun n => (rest n afterTwo36).length) = [54,53,52,51,50,49,48,47,46,45] := by decide +kernel
end EFLNextDec10.TwoCut
