module
public import EFL13.M33Three.GeomTwoQuad
public import EFL13.M33Three.Quad99Flags
@[expose] public section

namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13M33Stars EFL13RankSixCatalogue Finset EFLTwoQuadTypes

open EFLQuadFlags
private theorem card_num (m : Nat) :
    (line m).card = (List.finRange 13).countP (fun i => m.testBit i.val) := by
  unfold line
  rw [← List.toFinset_finRange 13]
  simpa only [Bool.decide_eq_true] using
    (List.nodup_finRange 13).card_eq_countP (P := fun i => m.testBit i.val = true)

private theorem extend_root {a b r} (ok : extraShort a b r = true)
    (base : CoreSol {line a,line b}) : CoreSol (decoded r) := by
  simp only [extraShort,Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨ha,hb⟩,small⟩ := ok
  intro Q lin sz sub big
  apply base Q lin sz
  · exact insert_subset (sub (mem_image_of_mem _ (List.mem_toFinset.mpr ha)))
      (singleton_subset_iff.mpr (sub (mem_image_of_mem _ (List.mem_toFinset.mpr hb))))
  · intro L hl large
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (big L hl large)
    have h := List.all_eq_true.mp small m (List.mem_toFinset.mp hm)
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with (rfl | rfl) | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
    · rw [card_num] at large
      omega

theorem roots38_from_disjoint (base : CoreSol (decoded [15,480])) :
    ∀ r ∈ roots0, CoreSol (decoded r) := by
  intro r hr
  apply extend_root (List.all_eq_true.mp shapes0 r hr)
  apply pair (D := four) (E := quadAway) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change CoreSol twoAway
  rw [← twoAway_decode]
  exact base

theorem roots61_from_intersecting (base : CoreSol (decoded [15,449])) :
    ∀ r ∈ roots1, CoreSol (decoded r) := by
  intro r hr
  apply extend_root (List.all_eq_true.mp shapes1 r hr)
  apply pair (D := four) (E := quadTouch) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change CoreSol twoTouch
  rw [← twoTouch_decode]
  exact base
end EFL13M33Three.TwoAnchors
