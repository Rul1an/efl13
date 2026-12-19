module
public import EFL13.TwoFivesOneQuad.Normal
public import EFL13.SkCert
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace EFLThreeFivesZeroQuad
open Finset EFL13Geometry EFLTwoFivesOneQuad
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cores3 : Fin 4 → List Nat
  | 0 => [31, 992, 7201]
  | 1 => [31, 496, 3617]
  | 2 => [31, 496, 7681]
  | 3 => [31, 496, 7696]

private def candidatesfalse : List Nat := [3617, 3618, 3620, 3624, 3649, 3650, 3652, 3656, 3713, 3714, 3716, 3720, 3841, 3842, 3844, 3848, 5665, 5666, 5668, 5672, 5697, 5698, 5700, 5704, 5761, 5762, 5764, 5768, 5889, 5890, 5892, 5896, 6689, 6690, 6692, 6696, 6721, 6722, 6724, 6728, 6785, 6786, 6788, 6792, 6913, 6914, 6916, 6920, 7201, 7202, 7204, 7208, 7233, 7234, 7236, 7240, 7297, 7298, 7300, 7304, 7425, 7426, 7428, 7432, 7681, 7682, 7684, 7688, 7696, 7712, 7744, 7808, 7936]

private theorem rowLookupfalse : ∀ m ∈ candidatesfalse,
    ∃ i : Fin 4, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB false, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores3 i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatesfalse,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨1, (Equiv.swap (0 : Fin 13) 1), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨1, (Equiv.swap (5 : Fin 13) 6), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨1, (Equiv.swap (11 : Fin 13) 12), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (10 : Fin 13) 12).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (9 : Fin 13) 12).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨2, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (0 : Fin 13) 1), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨3, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
private def candidatestrue : List Nat := [7201, 7202, 7204, 7208, 7216, 7233, 7234, 7236, 7240, 7248, 7297, 7298, 7300, 7304, 7312, 7425, 7426, 7428, 7432, 7440, 7681, 7682, 7684, 7688, 7696]

private theorem rowLookuptrue : ∀ m ∈ candidatestrue,
    ∃ i : Fin 4, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB true, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores3 i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatestrue,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (0 : Fin 13) 1), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)), by decide +kernel⟩
  · exact ⟨0, (Equiv.swap (5 : Fin 13) 6), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩

private def fiveCandidates (apart : Bool) : Family :=
  ((univ : Line).powersetCard 5).filter (fun L =>
    (L ∩ anchorA).card ≤ 1 ∧ (L ∩ anchorB apart).card ≤ 1)

private theorem allMeet : fiveCandidates false = (candidatesfalse.map EFLSK.maskSet).toFinset := by
  decide +kernel

private theorem allApart : fiveCandidates true = (candidatestrue.map EFLSK.maskSet).toFinset := by
  decide +kernel

theorem finite_cover5 (apart : Bool) (L : Line) (l5 : L.card = 5)
    (la : (L ∩ anchorA).card ≤ 1) (lb : (L ∩ anchorB apart).card ≤ 1) :
    ∃ i : Fin 4, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB apart, L} : Family).image
        (fun M : Line => M.image e) = ((cores3 i).map EFLSK.maskSet).toFinset := by
  have hm : L ∈ fiveCandidates apart :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ L,l5⟩,la,lb⟩
  cases apart
  · rw [allMeet] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookupfalse m entry
  · rw [allApart] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookuptrue m entry

end EFLThreeFivesZeroQuad
