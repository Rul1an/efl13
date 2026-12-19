module
public import EFL13.M33Three.FanStarHall
public import EFL13.M33Three.FanSwap
@[expose] public section
namespace EFLFan
open Finset
variable {V C I : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
variable {F : Edges V}
variable [Fintype V] [Fintype I] [DecidableEq I]
theorem star_assignment (sz : Pairs F) (v : I → V) (inj : Function.Injective v)
    (room : Fintype.card I ≤ Fintype.card C)
    (exception : V)
    (deg : ∀ i, (atPt F (v i)).card + 2 ≤ Fintype.card C + (if v i = exception then 1 else 0))
    (existsC : ∃ c : Finset V → C, Valid F c) :
    ∃ c : Finset V → C, Valid F c ∧
       ∃ d : I → C, Function.Injective d ∧ ∀ i, d i ∉ used F c (v i) := by
  let P := fun t : I → Finset C => ∃ c, Valid F c ∧ t = options F v c
  have many : ∀ t, P t → ∀ R : Finset I, 2 * R.card ≤ (∑ i ∈ R, (t i).card) + 1 := by
    rintro t ⟨c,hc,rfl⟩ R
    have le (i) (_ : i ∈ R) :
        2 ≤ (options F v c i).card + (if v i = exception then 1 else 0) := by
      rw [options,card_compl,used,card_image_of_injOn (hc (v i))]
      have := deg i
      omega
    have h := sum_le_sum le
    rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at h
    have small : (R.filter (fun i => v i = exception)).card ≤ 1 :=
      card_le_one.mpr fun i hi j hj => inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    omega
  have swap : ∀ t, P t → ∀ (S : Finset I) (a b : C), a ∉ offer t S →
      2 < (S.filter fun i => b ∈ t i).card → ∃ g, P g ∧ Change t g a b S := by
    rintro t ⟨c,hc,rfl⟩ S a b _miss mult
    obtain ⟨e,he,h⟩ := switch_lists sz v inj hc S a b mult
    exact ⟨_,⟨e,he,rfl⟩,h⟩
  obtain ⟨c,hc⟩ := existsC
  obtain ⟨_,⟨e,he,rfl⟩,d,hd,mem⟩ := obtain_star_hall P room many swap ⟨_,c,hc,rfl⟩
  exact ⟨e,he,d,hd,fun i => mem_compl.mp (mem i)⟩
end EFLFan
