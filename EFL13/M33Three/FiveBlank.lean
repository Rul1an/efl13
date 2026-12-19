module
public import EFL13.M33Three.FiveShape

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}
theorem chooseBlank {H : Family} {T : Line} {a b c : Fin 13}
    (eq : T = {a,b,c}) (g : Line → Fin 13)
    (size : (through H a).card + (through H b).card + (through H c).card ≤ 8) :
    ∃ k : Fin 13, k.val < 9 ∧ ∀ M ∈ H, (M ∩ T).Nonempty → g M ≠ k := by
  let S := (univ : Line).filter (fun x => x.val < 9)
  let F := through H a ∪ through H b ∪ through H c
  have large : S.card = 9 := by decide +kernel
  have small : F.card ≤ 8 := by
    have := card_union_le (through H a) (through H b)
    have := card_union_le (through H a ∪ through H b) (through H c)
    unfold F
    omega
  obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card
    (show (F.image g).card < S.card from card_image_le.trans_lt (by omega))
  obtain ⟨m,n⟩ := mem_sdiff.mp hk
  refine ⟨k,(mem_filter.mp m).2,?_⟩
  rintro M hM ⟨x,hx⟩ same
  obtain ⟨xm,xt⟩ := mem_inter.mp hx
  apply n
  refine mem_image.mpr ⟨M,?_,same⟩
  simp only [eq,mem_insert,mem_singleton] at xt
  simp only [F,through,mem_union,mem_filter]
  grind

end EFL13M33Three.TriFive
