module
public import EFL13.M33Three.QuadNineField
@[expose] public section
namespace EFL13M33Three.QuadNine.Field
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
variable {Y H : Line}

theorem splitNine (h : H ⊆ Y) (nine : Y.card = 9) (three : H.card = 3) :
    ∃ σ : P ↪ P, Y.map σ = firstNine ∧ H.map σ ⊆ room 448 ∧ (Y \ H).map σ ⊆ room 63 := by
  classical
  have six : (Y \ H).card = 6 := by rw [card_sdiff_of_subset h,nine,three]
  let g := (H.equivFinOfCardEq three).trans
    ((room 448).equivFinOfCardEq (by decide +kernel : (room 448).card = 3)).symm
  let f := ((Y \ H).equivFinOfCardEq six).trans
    ((room 63).equivFinOfCardEq (by decide +kernel : (room 63).card = 6)).symm
  let v (x : ↥Y) : P := if t : x.val ∈ H then (g ⟨x.val,t⟩).val
    else (f ⟨x.val,mem_sdiff.mpr ⟨x.property,t⟩⟩).val
  have sep : Disjoint (room 448) (room 63) := by decide +kernel
  have inj : Function.Injective v := by
    intro x y e
    unfold v at e
    split at e <;> split at e
    · exact Subtype.ext (congrArg (fun t : ↥H => t.val) (g.injective (Subtype.ext e)))
    · rename_i hx hy
      exact (disjoint_left.mp sep (g ⟨x.val,hx⟩).property (e.symm ▸
        (f ⟨y.val,mem_sdiff.mpr ⟨y.property,hy⟩⟩).property)).elim
    · rename_i hx hy
      exact (disjoint_left.mp sep (g ⟨y.val,hy⟩).property (e ▸
        (f ⟨x.val,mem_sdiff.mpr ⟨x.property,hx⟩⟩).property)).elim
    · exact Subtype.ext (congrArg (fun t : ↥(Y \ H) => t.val) (f.injective (Subtype.ext e)))
  let t : ↥Y ↪ P := Function.Embedding.subtype (· ∈ Y)
  let q : ↥Y ↪ P := ⟨v,inj⟩
  let rel := t.toEquivRange.symm.trans q.toEquivRange
  let σ : P ↪ P := rel.extendSubtype.toEmbedding
  have lab (i : ↥Y) : σ i.val = v i := by
    change rel.extendSubtype (t i) = q i
    rw [Equiv.extendSubtype_apply_of_mem rel (t i) ⟨i,rfl⟩]
    change q (t.toEquivRange.symm (t.toEquivRange i)) = _
    rw [Equiv.symm_apply_apply]
  have hidden : H.map σ ⊆ room 448 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rw [lab ⟨y,h hy⟩]
    simp only [v,dite_eq_left hy]
    exact (g ⟨y,hy⟩).property
  have rest : (Y \ H).map σ ⊆ room 63 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨i,j⟩ := mem_sdiff.mp hy
    rw [lab ⟨y,i⟩]
    simp only [v,dite_eq_right j]
    exact (f ⟨y,hy⟩).property
  refine ⟨σ,eq_of_subset_of_card_le ?_ ?_,hidden,rest⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    by_cases z : y ∈ H
    · exact (mem_filter.mp (hidden (mem_map_of_mem σ z))).1
    exact (mem_filter.mp (rest (mem_map_of_mem σ (mem_sdiff.mpr ⟨hy,z⟩)))).1
  · rw [card_map,nine];decide +kernel

end EFL13M33Three.QuadNine.Field
