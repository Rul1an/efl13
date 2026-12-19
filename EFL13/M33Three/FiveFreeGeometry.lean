module
public import EFL13.M33Three.FiveFreeDense
public import EFL13.Rank5Local.K8Normalize
public import EFL13.PairCompletion

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset EFLOuter8 EFLRainbow8 EFL13RankSixCatalogue EFL13Completion EFLMask EFL13Geometry

theorem spare_of_perm {F : Family} {L : LL.Line} (p : Equiv.Perm (Fin 13))
    (h : Spare (permFamily p F) (L.map p.toEmbedding)) : Spare F L := by
  obtain ⟨color, reserved, proper⟩ := h
  let send (M : ↥F) : ↥(permFamily p F) :=
    ⟨M.val.map p.toEmbedding, mem_image.mpr ⟨M.val, M.property, rfl⟩⟩
  refine ⟨fun M => color (send M), fun M e => map_injective _ (reserved (send M) e),
    fun M N hne hmeet => proper _ _ ?_ ?_⟩
  · intro he
    exact hne (Subtype.ext (map_injective _ (congrArg Subtype.val he)))
  · obtain ⟨x, hxM, hxN⟩ := hmeet
    exact ⟨p x, mem_map.mpr ⟨x,hxM,rfl⟩, mem_map.mpr ⟨x,hxN,rfl⟩⟩

private theorem sdiff_card (M : LL.Line) :
    (M \ EFLOuter8.base).card = (cut outPoint M).card := by rw [← cuts, card_map]

private theorem atlas_pairs :
    allSpaces.all (fun n => !(n.2.all (fun m => (decode 8 m).card == 2)) || decide (n = space68)) = true := by
  decide +kernel

/-- An arbitrary exact space, with no labelling, key or ordering supplied by the caller. -/
theorem geometric {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (hl : L ∈ F)
    (five : L.card = 5) (pairs : EFLK8Star.pairSystem F L) (many : 12 ≤ count F 3) :
    Spare F L := by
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
    rw [← eq, ← sdiff_card] at lower ⊢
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
  have m : 12 ≤ count (permFamily p.symm F) 3 := by
    unfold count
    rwa [EFLM31One.perm_filter p.symm F (·=3),EFL13R6Inv.card_perm]
  apply spare_of_perm p.symm
  rw [back]
  rw [eq] at space m ⊢
  exact dense k space m

end EFL13M33Three.FiveFree
