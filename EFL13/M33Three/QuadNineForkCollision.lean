module
public import EFL13.M33Three.QuadNineForkEdges
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Full (R : Fin 3 → Matching) : Prop where
  two : ∀ i, ∀ e ∈ R i, e.card = 2
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  four : ∀ i, (R i).card = 4
  cover : ∀ i, (R i).biUnion id = univ.erase 0
  matchAt : ∀ i, (↑(R i) : Set Edge).PairwiseDisjoint id
  rainbow : ∀ i, Set.InjOn ink (↑(R i) : Set Edge)

variable {R : Fin 3 → Matching} {C : Finset Shade}
theorem Full.off (h : Full R) (i) (e) (m : e ∈ R i) : (0 : Shade) ∉ e := by
  intro z
  have t : (0 : Shade) ∈ (R i).biUnion id := mem_biUnion.mpr ⟨e,m,z⟩
  rw [h.cover i] at t
  exact notMem_erase _ _ t

theorem Full.size (h : Full R) (i) : (inks (R i)).card = 4 :=
  (card_image_of_injOn (h.rainbow i)).trans (h.four i)

theorem Full.balance (h : Full R) (i) : ∑ x ∈ inks (R i), x = 0 := by
  unfold inks
  rw [sum_image (h.rainbow i)]
  have sum : ∑ e ∈ R i, ink e = ∑ x ∈ (R i).biUnion id, x :=
    (sum_biUnion (h.matchAt i)).symm
  rw [sum,h.cover i]
  decide +kernel

theorem Full.collision (h : Full R) (same : ∀ i, inks (R i) = C)
    (z : Shade) (nz : z ≠ 0) (first : z ∈ C) (second : z+z ∈ C) : False := by
  have get (i) : ∃ e ∈ R i, z ∈ e := by
    have mem : z ∈ (R i).biUnion id := by
      rw [h.cover i]
      exact mem_erase.mpr ⟨nz,mem_univ _⟩
    exact mem_biUnion.mp mem
  choose e on atZ using get
  let f (i : Fin 3) := ink (e i)
  have inj : Function.Injective f := by
    intro i j eq
    have ident := unique (h.two i _ (on i)) (h.two j _ (on j)) (atZ i) (atZ j) eq
    by_contra ne
    exact disjoint_left.mp (h.apart i j ne) (on i) (ident.symm ▸ on j)
  have sub : univ.image f ⊆ (C.erase z).erase (z+z) := by
    intro v m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have mem : f i ∈ C := by rw [← same i]; exact mem_image_of_mem ink (on i)
    obtain ⟨y,ne,eq⟩ := other (h.two i _ (on i)) (atZ i)
    have val : f i = z+y := by unfold f; rw [eq,pairInk ne]
    have ny : y ≠ 0 := by
      intro ez
      exact h.off i _ (on i) (by rw [eq,ez];simp)
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem⟩⟩
    · exact fun hz => ne (add_left_cancel (val.symm.trans hz)).symm
    · exact fun hz => ny (add_left_cancel ((val.symm.trans hz).trans (add_zero z).symm))
  have card : C.card = 4 := (congrArg card (same 0)).symm.trans (h.size 0)
  have neq : z+z ≠ z := fun eq => nz (add_left_cancel (eq.trans (add_zero z).symm))
  have bd := card_le_card sub
  rw [card_image_of_injective _ inj,card_erase_of_mem (mem_erase.mpr ⟨neq,second⟩),
    card_erase_of_mem first,card] at bd
  exact (by decide : ¬(univ : Finset (Fin 3)).card ≤ 4-1-1) bd
end EFL13M33Three.QuadNine.Fork
