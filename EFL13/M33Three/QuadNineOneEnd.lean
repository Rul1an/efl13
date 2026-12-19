module
public import EFL13.M33Three.QuadNineOneMix
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 3200000
variable {F : Family} {L : Line}

theorem Quad.singleOfTwo (S : Quad F L) (few : (outer F L).card ≤ 2)
    (strong : ∀ x, 2 ≤ deg (outer F L) x → 2 ≤ deg (Anc F L) x) :
    ∃ z, SingleCross F L z := by
  by_cases h : ∃ z, 2 ≤ deg (outer F L) z
  swap
  · push Not at h
    exact ⟨0,fun x => Or.inl (by have := h x; omega)⟩
  obtain ⟨z,hz⟩ := h
  obtain ⟨A,i,B,j,d⟩ := one_lt_card.mp (show 1 < (thru (outer F L) z).card from hz)
  obtain ⟨a,za⟩ := mem_thru.mp i
  obtain ⟨b,zb⟩ := mem_thru.mp j
  have ab := S.g.linear A (mem_filter.mp (mem_filter.mp a).1).1 B (mem_filter.mp (mem_filter.mp b).1).1 d
  refine ⟨z,?_⟩
  intro x
  by_cases lo : deg (outer F L) x ≤ 1
  · exact Or.inl lo
  have hi : 2 ≤ deg (outer F L) x := by omega
  have sub : thru (outer F L) x ⊆ outer F L := fun _ m => (mem_thru.mp m).1
  have eq := eq_of_subset_of_card_le sub (few.trans hi)
  have both : x ∈ A ∩ B := mem_inter.mpr
    ⟨(mem_thru.mp (eq.symm ▸ a : A ∈ thru (outer F L) x)).2,
     (mem_thru.mp (eq.symm ▸ b : B ∈ thru (outer F L) x)).2⟩
  exact Or.inr ⟨card_le_one.mp ab x both z (mem_inter.mpr ⟨za,zb⟩),
    le_antisymm ((card_le_card sub).trans few) hi,strong x hi⟩

theorem Quad.twoResidual (S : Quad F L) (fail : ¬Colorable F)
    (many : 14 ≤ count F 3) (few : (outer F L).card ≤ 2) :
    (outer F L).card = 2 ∧ ∃ x ∈ outside L,
      deg (outer F L) x = 2 ∧ deg (Anc F L) x ≤ 1 := by
  have bad : ¬∀ x, 2 ≤ deg (outer F L) x → 2 ≤ deg (Anc F L) x := by
    intro strong
    obtain ⟨z,ok⟩ := S.singleOfTwo few strong
    rw [S.tally] at many
    exact fail (S.dozenCross ok (by omega))
  push Not at bad
  obtain ⟨x,hx,lo⟩ := bad
  have lim : deg (outer F L) x ≤ (outer F L).card :=
    card_le_card (show thru (outer F L) x ⊆ outer F L from fun _ m => (mem_thru.mp m).1)
  obtain ⟨A,m⟩ := card_pos.mp (show 0 < (thru (outer F L) x).card from lt_of_lt_of_le (by decide : 0 < 2) hx)
  obtain ⟨a,t⟩ := mem_thru.mp m
  exact ⟨by omega,x,exteriorSub a t,by omega,by omega⟩
end EFL13M33Three.QuadNine
