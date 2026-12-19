module
public import EFL13.Rank5Local.K8CompleteGraph
@[expose] public section

namespace EFLK8Complete
open Finset EFLOuter8 EFLRainbow8 EFL13RankSixCatalogue EFL13Completion EFLMask

theorem open_outer_counts :
    EFLBoxResults.S47.remaining.length = 4 ∧
    (EFLHighResults.S27.remaining.erase space68).length = 25 := by decide +kernel

private theorem atlas_pairs :
    allSpaces.all (fun n => !(n.2.all (fun m => (decode 8 m).card == 2)) || decide (n = space68)) = true := by
  decide +kernel

/-- An arbitrary exact space, with no labelling, key or ordering supplied by the caller. -/
theorem geometric {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (hl : L ∈ F)
    (five : L.card = 5) (pairs : EFLK8Star.pairSystem F L) (limit : F.card ≤ 54) :
    Colorable F := by
  classical
  have cap (M) (hm : M ∈ F) (ne : M ≠ L) : M.card ≤ 4 := by
    have meet := g.linear M hm L hl ne
    have size := card_sdiff_add_card_inter M L
    by_contra! h
    have two : 2 ≤ (M \ L).card := by omega
    have hp : M ∈ LL.Hp F L := mem_filter.mpr ⟨hm,.inr two⟩
    have exactTwo := pairs M (mem_union.mpr ((LL.hp_cases hp).resolve_left ne))
    omega
  obtain ⟨p,image,n,mem,proj⟩ := all_labels g five cap
  have back : L.map p.symm.toEmbedding = EFLOuter8.base := by rw [← image]; simp [map_map]
  have anchored := EFLK8Rows.perm_pairs p.symm F L pairs g hl
  rw [back] at anchored
  have allTwo : n.2.all (fun m => (decode 8 m).card == 2) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have h : decode 8 m ∈ projected outPoint (permFamily p.symm F) := by
      rw [proj]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
    obtain ⟨member,lower⟩ := mem_filter.mp h
    obtain ⟨M,hM,eq⟩ := mem_image.mp member
    rw [← eq, ← EFLK8KeyGeometry.sdiff_card] at lower ⊢
    have ne : M ≠ EFLOuter8.base := by rintro rfl; simp at lower
    have hp : M ∈ LL.Hp (permFamily p.symm F) EFLOuter8.base := mem_filter.mpr ⟨hM,.inr lower⟩
    exact beq_iff_eq.mpr (anchored M (mem_union.mpr ((LL.hp_cases hp).resolve_left ne)))
  have unique := List.all_eq_true.mp atlas_pairs n mem
  have id : n = space68 := by simpa [allTwo] using unique
  subst n
  have bf : EFLOuter8.base ∈ permFamily p.symm F := mem_image.mpr ⟨L,hl,back⟩
  have space := EFL13R6Brug.space_perm p.symm g
  obtain ⟨k,_,eq⟩ := encoded space bf proj (all_bound space68 mem)
  change permFamily p.symm F = keyFamily edges k at eq
  have bound := (EFL13R6Inv.card_perm (F := F) p.symm).le.trans limit
  apply colorable_of_permFamily p.symm
  rw [eq] at space bound ⊢
  exact key k space bound

end EFLK8Complete
