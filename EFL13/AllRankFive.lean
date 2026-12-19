module
public import EFL13.Outer8.AllEncode
public import EFL13.Submission74
@[expose] public section
namespace EFL13Geometry
open Finset EFLOuter8 EFLRestColours EFL13Completion EFLNextDec10 EFL13RankSixCatalogue
/-- Canonical anchor assignments on all 59 outside spaces with blocks of size at most four. -/
theorem rank_five_all_keys (keys : ∀ n ∈ allSpaces, CanonicalOK n) {Q : Family}
    (g : LL.Space Q) (mem : PendingAfter36 Q) {L : LL.Line} (lf : L ∈ Q) (five : L.card=5)
    (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 4) : Colorable Q := by
  obtain ⟨perm,n,hn,k,_,eq⟩ := all_code g lf five cap
  let F := permFamily perm.symm Q
  have space : LL.Space F := EFL13R6Brug.space_perm perm.symm g
  have pending_map {A : Family} (p : Equiv.Perm LL.P) (h : PendingAfter36 A) : PendingAfter36 (permFamily p A) := by
    have cnt (j : Nat) : count (permFamily p A) j = count A j := by
      unfold count;rw [EFLM31One.perm_filter p A (·=j),EFL13R6Inv.card_perm]
    unfold PendingAfter36 at h ⊢
    simpa only [EFL13R6Inv.card_perm,cnt] using h
  have pending : PendingAfter36 F := pending_map _ mem
  obtain ⟨p,fix,valid⟩ := first_seen (n.2.map k) 0
  have eq2 : permFamily (act p) F = keyFamily n.2 (p ∘ k) := by
    change permFamily (act p) (permFamily perm.symm Q) = _
    rw [eq];exact image_key (all_bound n hn) k p (fix 0 (by decide))
  have sp := EFL13R6Brug.space_perm (act p) space
  have hp := pending_map (act p) pending
  rw [eq2] at sp hp
  apply colorable_of_permFamily perm.symm
  apply colorable_of_permFamily (act p)
  change Colorable (permFamily (act p) F)
  rw [eq2]
  exact keys n hn _ (by simpa only [List.map_map] using valid) sp hp
end EFL13Geometry
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_with_all_rank_five_keys (keys : ∀ n ∈ EFLOuter8.allSpaces, EFLOuter8.CanonicalOK n)
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingQuad33 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_quad33
  intro Q sz lin cov cap mem a b sm one nr
  have prior : PendingAfter36 Q := List.mem_of_mem_erase (List.mem_of_mem_erase mem)
  by_cases has : (Q.filter (·.card=5)).Nonempty
  · obtain ⟨L,lf⟩ := has
    obtain ⟨inQ,five⟩ := mem_filter.mp lf
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,lf⟩
    have unique := (EFLOuter8.table_large _ prior pos).2
    apply rank_five_all_keys keys ⟨sz,lin,cov⟩ prior inQ five
    intro M mf ne
    have hi := cap M mf
    by_contra! h
    have same := card_le_one.mp (show (Q.filter (·.card=5)).card ≤ 1 from unique.le) M
      (mem_filter.mpr ⟨mf,by omega⟩) L lf
    exact ne same
  · apply lower Q sz lin cov _ mem a b sm one nr
    intro M mf
    have hi := cap M mf
    by_contra! h
    exact has ⟨M,mem_filter.mpr ⟨mf,by omega⟩⟩
end Erdos19
