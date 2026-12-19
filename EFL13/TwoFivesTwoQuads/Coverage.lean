module
public import EFL13.TwoFivesTwoQuads.Normal
public import EFL13.SkCert
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace EFLTwoFivesTwoQuads
open Finset EFL13Geometry

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cores : Fin 6 → List Nat
  | 0 => [31, 481, 1570, 2628]
  | 1 => [31, 481, 1570, 6180]
  | 2 => [31, 481, 1570, 6212]
  | 3 => [31, 481, 1570, 6657]
  | 4 => [31, 481, 1570, 6660]
  | 5 => [31, 992, 3105, 5186]

private def candidatesfalse : List Nat := [2628, 2632, 2640, 2692, 2696, 2704, 2820, 2824, 2832, 3140, 3144, 3152, 3204, 3208, 3216, 3332, 3336, 3344, 4676, 4680, 4688, 4740, 4744, 4752, 4868, 4872, 4880, 5188, 5192, 5200, 5252, 5256, 5264, 5380, 5384, 5392, 6180, 6184, 6192, 6210, 6212, 6216, 6224, 6274, 6276, 6280, 6288, 6402, 6404, 6408, 6416, 6657, 6660, 6664, 6672, 6720, 6784, 6912, 7169, 7172, 7176, 7184, 7232, 7296, 7424]

private theorem rowLookupfalse : ∀ m ∈ candidatesfalse,
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB false, baseQuad false, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatesfalse,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (2 : Fin 13) 3), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (6 : Fin 13) 7), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (9 : Fin 13) 10), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (11 : Fin 13) 12), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (9 : Fin 13) 10).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 9 10)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨1, (Equiv.swap (2 : Fin 13) 3), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)), by decide +kernel⟩
  · exact ⟨2, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (2 : Fin 13) 3), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (6 : Fin 13) 7), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨3, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨4, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨4, (Equiv.swap (2 : Fin 13) 3), by decide +kernel⟩
  · exact ⟨4, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨4, ((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)), by decide +kernel⟩
  · exact ⟨4, (((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)), by decide +kernel⟩
  · exact ⟨4, ((((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)), by decide +kernel⟩
  · exact ⟨3, (Equiv.swap (9 : Fin 13) 10), by decide +kernel⟩
  · exact ⟨4, (Equiv.swap (9 : Fin 13) 10), by decide +kernel⟩
  · exact ⟨4, ((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨4, (((Equiv.swap (2 : Fin 13) 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨4, (((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨4, ((((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)).trans (Equiv.swap 9 10)), by decide +kernel⟩
  · exact ⟨4, (((((((Equiv.swap (1 : Fin 13) 5).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 8)).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 4)).trans (Equiv.swap 9 10)), by decide +kernel⟩
private def candidatestrue : List Nat := [5186, 5188, 5192, 5200, 5250, 5252, 5256, 5264, 5378, 5380, 5384, 5392, 5634, 5636, 5640, 5648, 6210, 6212, 6216, 6224, 6274, 6276, 6280, 6288, 6402, 6404, 6408, 6416, 6658, 6660, 6664, 6672]

private theorem rowLookuptrue : ∀ m ∈ candidatestrue,
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB true, baseQuad true, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatestrue,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨5, (Equiv.swap (1 : Fin 13) 2), by decide +kernel⟩
  · exact ⟨5, ((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)), by decide +kernel⟩
  · exact ⟨5, (Equiv.swap (6 : Fin 13) 7), by decide +kernel⟩
  · exact ⟨5, ((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)), by decide +kernel⟩
  · exact ⟨5, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨5, (((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)), by decide +kernel⟩
  · exact ⟨5, (((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)), by decide +kernel⟩
  · exact ⟨5, ((((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)), by decide +kernel⟩
  · exact ⟨5, (Equiv.swap (10 : Fin 13) 11), by decide +kernel⟩
  · exact ⟨5, ((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((Equiv.swap (6 : Fin 13) 7).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, ((((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨5, (((((((Equiv.swap (1 : Fin 13) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 6 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 10 11)), by decide +kernel⟩
private def quadCandidates (apart : Bool) : Family :=
  ((univ : Line).powersetCard 4).filter (fun L =>
    (L ∩ anchorA).card ≤ 1 ∧ (L ∩ anchorB apart).card ≤ 1 ∧ (L ∩ baseQuad apart).card ≤ 1)

private theorem allMeet : quadCandidates false = (candidatesfalse.map EFLSK.maskSet).toFinset := by
  decide +kernel

private theorem allApart : quadCandidates true = (candidatestrue.map EFLSK.maskSet).toFinset := by
  decide +kernel

theorem finite_cover (apart : Bool) (L : Line) (l4 : L.card = 4)
    (la : (L ∩ anchorA).card ≤ 1) (lb : (L ∩ anchorB apart).card ≤ 1)
    (lk : (L ∩ baseQuad apart).card ≤ 1) :
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB apart, baseQuad apart, L} : Family).image
        (fun M : Line => M.image e) = ((cores i).map EFLSK.maskSet).toFinset := by
  have hm : L ∈ quadCandidates apart :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ L,l4⟩,la,lb,lk⟩
  cases apart
  · rw [allMeet] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookupfalse m entry
  · rw [allApart] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookuptrue m entry

end EFLTwoFivesTwoQuads
