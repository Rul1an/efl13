module
public import EFL13.M33Three.QuadSixAB
@[expose] public section

namespace EFL13M33Three.SixAB
open Finset

/-- An injection into the nine cells determines a catalogue word and the
permutation of the six exterior labels in its increasing list of cells. -/
theorem index_exterior {X : Type} [Fintype X] (six : Fintype.card X = 6)
    (g : X ↪ Fin 9) :
    ∃ j ∈ codes, ∃ e : X ≃ Fin 6, ∀ p : X, ((g p).val, (e p).val) ∈ (cells j).zipIdx := by
  classical
  let S := (univ : Finset X).map g
  let j := EFLMask.mask S
  have bounded : j < 512 := by
    have le : EFLMask.mask S ≤ EFLMask.mask (univ : Finset (Fin 9)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
    have top : EFLMask.mask (univ : Finset (Fin 9)) = 511 := by decide +kernel
    omega
  have eq : (cells j).toFinset = S.map Fin.valEmbedding := by
    ext k
    simp only [cells,List.mem_toFinset,List.mem_filter,List.mem_range,j,EFLMask.testBit_mask]
    constructor
    · exact And.right
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact ⟨i.isLt,h⟩
  have nd : (cells j).Nodup := List.nodup_range.filter _
  have len : (cells j).length = 6 := by
    have := congrArg Finset.card eq
    simpa [List.toFinset_card_of_nodup nd,S,six] using this
  have hj : j ∈ codes := List.mem_filter.mpr ⟨List.mem_range.mpr bounded,beq_iff_eq.mpr len⟩
  have mem (p : X) : (g p).val ∈ cells j := by
    apply List.mem_toFinset.mp
    rw [eq]
    exact mem_map.mpr ⟨g p,mem_map.mpr ⟨p,mem_univ _,rfl⟩,rfl⟩
  let idx (p : X) : Fin 6 := ⟨(cells j).idxOf (g p).val, len ▸ (List.idxOf_lt_length_iff.mpr (mem p))⟩
  have atIdx (p : X) : (cells j)[(idx p).val]? = some (g p).val := by
    exact List.getElem?_idxOf (mem p)
  have inj : Function.Injective idx := by
    intro p q eq
    apply g.injective
    apply Fin.ext
    have e := atIdx p
    rw [eq,atIdx q] at e
    exact (Option.some.inj e).symm
  have onto := (Fintype.bijective_iff_injective_and_card idx).mpr ⟨inj,by simpa using six⟩
  exact ⟨j,hj,Equiv.ofBijective idx onto,fun p => List.mem_zipIdx_iff_getElem?.mpr (atIdx p)⟩
end EFL13M33Three.SixAB
