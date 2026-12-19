module
public import EFL13.Submission76
public import EFL13.Outer8.Encode
@[expose] public section
namespace EFL13Geometry
open Finset EFLNextDec10 EFL13Completion EFL13RankSixCatalogue EFLOuter8 EFLRestColours

def lowFive (Q : Family) : Prop := ∃ L ∈ Q, L.card = 5 ∧
  (∀ M ∈ Q, M ≠ L → M.card ≤ 4) ∧ (EFL13Rank5.H67 Q L).card ≤ 1

/-- It suffices to colour realizable keys in the remaining length profiles. -/
def LowKeyTask : Prop := ∀ n ∈ lowSpaces, ∀ key : Nat → Fin 6,
  let F := rawFamily (lineMasks n.2 (pack n.2 key))
  Owner F n.2 key → LL.Space F → PendingAfter36 F → Colorable F

theorem lowFive_of_keys (keys : LowKeyTask) {Q : Family} (g : LL.Space Q) (mem : PendingAfter36 Q)
    (low : lowFive Q) : Colorable Q := by
  obtain ⟨L,lf,five,cap,high⟩ := low
  obtain ⟨p,n,hn,key,owner,eq⟩ := geometric_code g lf five cap high
  apply colorable_of_permFamily p.symm
  have space := EFL13R6Brug.space_perm p.symm g
  have cnt (k : Nat) : count (permFamily p.symm Q) k = count Q k := by
    unfold count;rw [EFLM31One.perm_filter p.symm Q (·=k),EFL13R6Inv.card_perm]
  have pending : PendingAfter36 (permFamily p.symm Q) := by
    unfold PendingAfter36 at mem ⊢
    simpa only [EFL13R6Inv.card_perm,cnt] using mem
  rw [eq] at owner space pending ⊢
  exact keys n hn key owner space pending
end EFL13Geometry

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_m36_keys (lowKeys : LowKeyTask)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter36 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_m36
  intro Q sz lin cov cap mem a b small one nr
  by_cases low : lowFive Q
  · exact lowFive_of_keys lowKeys ⟨sz,lin,cov⟩ mem low
  · exact remaining Q sz lin cov cap mem a b small one nr low
end Erdos19
