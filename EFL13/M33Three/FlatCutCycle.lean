module
public import EFL13.M33Three.FlatCutDoor
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
abbrev Palette := Finset (Fin 6)

theorem avoid {A : Palette} (ha : 2 ≤ A.card) (x : Fin 6) : ∃ i ∈ A, i ≠ x := by
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Palette).card < A.card by rw [card_singleton]; omega)
  exact ⟨i,hi,by simpa using out⟩

theorem cycle {A B C D : Palette}
    (a : 2 ≤ A.card) (b : 2 ≤ B.card) (c : 2 ≤ C.card) (d : 2 ≤ D.card) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ D, i ≠ j ∧ j ≠ k ∧ k ≠ l ∧ i ≠ l := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  by_cases ic : i ∈ C
  · obtain ⟨j,hj,ji⟩ := avoid b i
    obtain ⟨l,hl,li⟩ := avoid d i
    exact ⟨i,hi,j,hj,i,ic,l,hl,ji.symm,ji,li.symm,li.symm⟩
  by_cases id : i ∈ D
  · obtain ⟨p,hp,pi⟩ := avoid a i
    obtain ⟨j,hj,jp⟩ := avoid b p
    obtain ⟨k,hk,kj⟩ := avoid c j
    exact ⟨p,hp,j,hj,k,hk,i,id,jp.symm,kj.symm,fun e => ic (e ▸ hk),pi⟩
  obtain ⟨j,hj,ji⟩ := avoid b i
  obtain ⟨k,hk,kj⟩ := avoid c j
  obtain ⟨l,hl,lk⟩ := avoid d k
  exact ⟨i,hi,j,hj,k,hk,l,hl,ji.symm,kj.symm,lk.symm,fun e => id (e ▸ hl)⟩

end EFL13M33Three.Outside.Regular.FlatCut
