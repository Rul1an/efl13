module
public import EFL13.HighNine.NineCover
@[expose] public section

namespace EFLOuterNine
open Finset EFL13Geometry
set_option maxHeartbeats 0

def longSupport (Q : Family) : Line := (long Q).biUnion id

/-- The two-quad, six-triple profile on thirteen points, with at most nine points
in the union of the non-pair lines. The ordinary pair lines need not be complete. -/
theorem color_56_48_6_2_small_support (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (six : count Q 3 = 6) (two : count Q 4 = 2)
    (support : (longSupport Q).card ≤ 9) : EFL13Completion.Colorable Q := by
  obtain ⟨A,B,neq,qab⟩ := card_eq_two.mp (show (quads Q).card = 2 from two)
  have Aq : A ∈ quads Q := by rw [qab]; simp
  have Bq : B ∈ quads Q := by rw [qab]; simp
  obtain ⟨aQ,a4⟩ := mem_filter.mp Aq
  obtain ⟨bQ,b4⟩ := mem_filter.mp Bq
  obtain ⟨U,hu,u9⟩ := padded support
  have largeU {L : Line} (hL : L ∈ Q) (big : 3 ≤ L.card) : L ⊆ U :=
    fun z hz => hu (mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hL,big⟩,hz⟩)
  obtain ⟨meet,e,eqA,eqB,eqU⟩ :=
    anchor_normal a4 b4 u9 (largeU aQ (by omega)) (largeU bQ (by omega)) (lin A aQ B bQ neq)
  let R := Q.map (EFLLeeg15.lineEmb e)
  have mapR : Q.map (EFLLeeg15.lineEmb e) = R := rfl
  obtain ⟨rs,rl⟩ := colour_of_map size lin e mapR
  apply from_map e mapR
  refine normalized meet R rs rl ?_ ?_ ?_ ?_
  · intro L hl
    obtain ⟨M,hm,rfl⟩ := mem_map.mp hl
    rw [EFLLeeg15.card_lineEmb]
    exact cap M hm
  · change ((Q.map (EFLLeeg15.lineEmb e)).filter (fun L => L.card = 3)).card = 6
    rw [EFLLeeg15.filter_map_lineEmb _ _ (fun n => n = 3),card_map]
    exact six
  · change (Q.map (EFLLeeg15.lineEmb e)).filter (fun L => L.card = 4) = _
    rw [EFLLeeg15.filter_map_lineEmb _ _ (fun n => n = 4)]
    change (quads Q).map (EFLLeeg15.lineEmb e) = _
    rw [qab,map_insert,map_singleton,EFLLeeg15.lineEmb_apply,EFLLeeg15.lineEmb_apply,eqA,eqB]
  · intro L hl
    obtain ⟨hR,l3⟩ := mem_filter.mp hl
    obtain ⟨M,hm,rfl⟩ := mem_map.mp hR
    rw [EFLLeeg15.card_lineEmb] at l3
    have huM : M ⊆ U := largeU hm (by omega)
    rw [← eqU,EFLLeeg15.lineEmb_apply]
    exact map_subset_map.mpr huM

#check @color_56_48_6_2_small_support
end EFLOuterNine
