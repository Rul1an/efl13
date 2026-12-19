module
public import EFL13.M33Three.QuadNineNinePull
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
def Common (R : Fin 4 → Family) (p : Lab) (u : Shade) :=
  Set.InjOn p (↑firstNine : Set Point) ∧
  (∀ i, i ≠ 0 → Rainbow p u (R i)) ∧
  (∀ U : Finset (Fin 4), 0 ∉ U →
    (∑ i ∈ U, Requests R i) ≤ (U.biUnion (fun i => free firstNine p u (R i))).card) ∧
  (∀ x ∈ firstNine, (∀ i, i ≠ 0 → x ∉ support (R i)) →
      ∃ i, i ≠ 0 ∧ x ∈ free firstNine p u (R i))

theorem commonPass {R : Fin 4 → Family} {p : Lab} {u : Shade} (h : Common R p u)
    (many : 3 ≤ (R 0).card) (first : Rainbow p u (R 0)) : SpaceFor firstNine R := by
  obtain ⟨lab,rain,hall,avail⟩ := h
  refine ⟨p,u,lab,?_,?_,?_⟩
  · intro i
    by_cases zero : i = 0
    · exact zero.symm ▸ first
    exact rain i zero
  · intro U
    have le := hall (U.erase 0) (notMem_erase _ _)
    have eq : ∑ i ∈ U.erase 0, Requests R i = ∑ i ∈ U, Requests R i :=
      sum_subset (erase_subset _ _) (fun i hi no => by
        have eq : i = 0 := Classical.byContradiction fun ne => no (mem_erase.mpr ⟨ne,hi⟩)
        rw [eq,Requests];omega)
    rw [eq] at le
    apply le.trans
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,m⟩
  intro x hx hidden
  obtain ⟨i,_,m⟩ := avail x hx (fun i _ => hidden i)
  exact ⟨i,m⟩

theorem bank {R W : Fin 4 → Family} (same : ∀ i, i ≠ 0 → R i = W i)
    (many : 3 ≤ (R 0).card) (bank : List (Lab × Shade))
    (valid : ∀ b ∈ bank, Common W b.1 b.2)
    (long : ∃ b ∈ bank, Rainbow b.1 b.2 (R 0)) : SpaceFor firstNine R := by
  obtain ⟨b,hb,pass⟩ := long
  obtain ⟨lab,rain,hall,avail⟩ := valid b hb
  apply commonPass _ many pass
  refine ⟨lab,fun i hi => by rw [same i hi];exact rain i hi,?_,?_⟩
  · intro U no
    have eq (i) (hi : i ∈ U) : R i = W i := same i (fun e => no (e ▸ hi))
    have sum : ∑ i ∈ U, Requests R i = ∑ i ∈ U, Requests W i :=
      sum_congr rfl fun i hi => by rw [Requests,eq i hi,Requests]
    rw [sum]
    apply (hall U no).trans
    apply card_le_card
    intro x h
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,by rw [eq i hi];exact m⟩
  intro x hx miss
  obtain ⟨i,hi,m⟩ := avail x hx (fun i hi => by rw [← same i hi];exact miss i hi)
  exact ⟨i,hi,by rw [same i hi];exact m⟩
end NineRows
end EFL13M33Three.QuadNine
