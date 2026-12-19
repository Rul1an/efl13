module
public import EFL13.TwoFivesOneQuad.Normal
public import EFL13.SkCert
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace EFLTwoFivesOneQuad
open Finset EFL13Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def cores : Fin 6 → List Nat
  | 0 => [31, 992, 3105]
  | 1 => [31, 992, 7200]
  | 2 => [31, 496, 1569]
  | 3 => [31, 496, 3585]
  | 4 => [31, 496, 3600]
  | 5 => [31, 496, 7680]

private def candidatesfalse : List Nat := [1569, 1570, 1572, 1576, 1601, 1602, 1604, 1608, 1665, 1666, 1668, 1672, 1793, 1794, 1796, 1800, 2593, 2594, 2596, 2600, 2625, 2626, 2628, 2632, 2689, 2690, 2692, 2696, 2817, 2818, 2820, 2824, 3105, 3106, 3108, 3112, 3137, 3138, 3140, 3144, 3201, 3202, 3204, 3208, 3329, 3330, 3332, 3336, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840, 4641, 4642, 4644, 4648, 4673, 4674, 4676, 4680, 4737, 4738, 4740, 4744, 4865, 4866, 4868, 4872, 5153, 5154, 5156, 5160, 5185, 5186, 5188, 5192, 5249, 5250, 5252, 5256, 5377, 5378, 5380, 5384, 5633, 5634, 5636, 5640, 5648, 5664, 5696, 5760, 5888, 6177, 6178, 6180, 6184, 6209, 6210, 6212, 6216, 6273, 6274, 6276, 6280, 6401, 6402, 6404, 6408, 6657, 6658, 6660, 6664, 6672, 6688, 6720, 6784, 6912, 7169, 7170, 7172, 7176, 7184, 7200, 7232, 7296, 7424, 7680]

private theorem rowLookupfalse : ∀ m ∈ candidatesfalse,
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB false, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatesfalse,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (0 : Fin 13) 1), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (5 : Fin 13) 6), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨2, (Equiv.swap (10 : Fin 13) 11), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (9 : Fin 13) 11).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨2, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)), by decide +kernel⟩
  · exact ⟨3, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨3, (Equiv.swap (0 : Fin 13) 1), by decide +kernel⟩
  · exact ⟨3, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨3, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨4, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨3, ((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)), by decide +kernel⟩
  · exact ⟨3, (((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)), by decide +kernel⟩
  · exact ⟨3, ((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)), by decide +kernel⟩
  · exact ⟨3, (((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (10 : Fin 13) 11).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (9 : Fin 13) 11).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 9)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨3, (Equiv.swap (11 : Fin 13) 12), by decide +kernel⟩
  · exact ⟨3, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨3, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨3, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨4, (Equiv.swap (11 : Fin 13) 12), by decide +kernel⟩
  · exact ⟨3, (((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨3, ((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨3, (((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨3, ((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨2, ((Equiv.swap (9 : Fin 13) 11).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨2, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 9 11)).trans (Equiv.swap 10 12)), by decide +kernel⟩
  · exact ⟨3, ((Equiv.swap (10 : Fin 13) 12).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨4, ((Equiv.swap (10 : Fin 13) 12).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((Equiv.swap (9 : Fin 13) 12).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨4, (((Equiv.swap (9 : Fin 13) 12).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, (((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨3, ((((((((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 9 12)).trans (Equiv.swap 10 9)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨5, (Equiv.refl (Fin 13)), by decide +kernel⟩
private def candidatestrue : List Nat := [3105, 3106, 3108, 3112, 3120, 3137, 3138, 3140, 3144, 3152, 3201, 3202, 3204, 3208, 3216, 3329, 3330, 3332, 3336, 3344, 3585, 3586, 3588, 3592, 3600, 5153, 5154, 5156, 5160, 5168, 5185, 5186, 5188, 5192, 5200, 5249, 5250, 5252, 5256, 5264, 5377, 5378, 5380, 5384, 5392, 5633, 5634, 5636, 5640, 5648, 6177, 6178, 6180, 6184, 6192, 6209, 6210, 6212, 6216, 6224, 6273, 6274, 6276, 6280, 6288, 6401, 6402, 6404, 6408, 6416, 6657, 6658, 6660, 6664, 6672, 7169, 7170, 7172, 7176, 7184, 7200, 7232, 7296, 7424, 7680]

private theorem rowLookuptrue : ∀ m ∈ candidatestrue,
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB true, EFLSK.maskSet m} : Family).image
        (fun L : Line => L.image e) = (cores i |>.map EFLSK.maskSet).toFinset := by
  intro m hm
  simp only [candidatestrue,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨0, (Equiv.swap (11 : Fin 13) 12), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, (((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 11 12)), by decide +kernel⟩
  · exact ⟨0, ((Equiv.swap (10 : Fin 13) 12).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, (((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨0, ((((((((((Equiv.swap (0 : Fin 13) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)).trans (Equiv.swap 10 12)).trans (Equiv.swap 11 10)), by decide +kernel⟩
  · exact ⟨1, (((((Equiv.swap (0 : Fin 13) 5).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 4 9)), by decide +kernel⟩
  · exact ⟨1, ((((((Equiv.swap (0 : Fin 13) 6).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 8)).trans (Equiv.swap 4 9)).trans (Equiv.swap 1 0)), by decide +kernel⟩
  · exact ⟨1, (((((((Equiv.swap (0 : Fin 13) 6).trans (Equiv.swap 1 7)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 8)).trans (Equiv.swap 4 9)).trans (Equiv.swap 2 0)).trans (Equiv.swap 2 1)), by decide +kernel⟩
  · exact ⟨1, ((((((((Equiv.swap (0 : Fin 13) 6).trans (Equiv.swap 1 7)).trans (Equiv.swap 2 8)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 9)).trans (Equiv.swap 3 0)).trans (Equiv.swap 3 1)).trans (Equiv.swap 3 2)), by decide +kernel⟩
  · exact ⟨1, (((((((((Equiv.swap (0 : Fin 13) 6).trans (Equiv.swap 1 7)).trans (Equiv.swap 2 8)).trans (Equiv.swap 3 9)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 0)).trans (Equiv.swap 4 1)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)), by decide +kernel⟩
  · exact ⟨1, (Equiv.refl (Fin 13)), by decide +kernel⟩
  · exact ⟨1, (Equiv.swap (5 : Fin 13) 6), by decide +kernel⟩
  · exact ⟨1, ((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)), by decide +kernel⟩
  · exact ⟨1, (((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)), by decide +kernel⟩
  · exact ⟨1, ((((Equiv.swap (5 : Fin 13) 6).trans (Equiv.swap 5 7)).trans (Equiv.swap 5 8)).trans (Equiv.swap 5 9)), by decide +kernel⟩
private def quadCandidates (apart : Bool) : Family :=
  ((univ : Line).powersetCard 4).filter (fun L =>
    (L ∩ anchorA).card ≤ 1 ∧ (L ∩ anchorB apart).card ≤ 1)

private theorem allMeet : quadCandidates false = (candidatesfalse.map EFLSK.maskSet).toFinset := by
  decide +kernel

private theorem allApart : quadCandidates true = (candidatestrue.map EFLSK.maskSet).toFinset := by
  decide +kernel

theorem finite_cover (apart : Bool) (L : Line) (l4 : L.card = 4)
    (la : (L ∩ anchorA).card ≤ 1) (lb : (L ∩ anchorB apart).card ≤ 1) :
    ∃ i : Fin 6, ∃ e : Fin 13 ≃ Fin 13,
      ({anchorA, anchorB apart, L} : Family).image
        (fun M : Line => M.image e) = ((cores i).map EFLSK.maskSet).toFinset := by
  have hm : L ∈ quadCandidates apart :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ L,l4⟩,la,lb⟩
  cases apart
  · rw [allMeet] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookupfalse m entry
  · rw [allApart] at hm
    obtain ⟨m,entry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact rowLookuptrue m entry

end EFLTwoFivesOneQuad
