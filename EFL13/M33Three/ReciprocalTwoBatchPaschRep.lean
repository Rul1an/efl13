module
public import EFL13.M33Three.ReciprocalTwoBatchSlimPull
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter

theorem paschRep : SlimEntry [7,25,42,52] 5 5 := by
  intro D A B C ls _ wide
  exfalso
  have large := wide rfl
  let S : Finset (Fin 13) := univ.filter (fun x : Fin 13 => x.val < 6)
  have size : S.card = 6 := by decide +kernel
  have small : support D ⊆ S := by
    intro x hx
    obtain ⟨M,m,xm⟩ := mem_biUnion.mp hx
    have listed : mask M ∈ [7,25,42,52] := by
      rw [← List.mem_toFinset,← ls]
      exact mem_image_of_mem _ m
    have bound : mask M < 2^6 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      omega
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hi
    have lt := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
    have bit := (bit_mask M x).mpr xm
    rw [Nat.testBit_lt_two_pow lt] at bit
    contradiction
  have := card_le_card small
  omega

end EFL13M33Three.QuadNine.Walk10
