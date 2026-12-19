module
public import EFL13.M33Three.QuadNineStages
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion
variable {L : Line} {x y : P}

def mark : Fin 4 ↪ P := ⟨fun i => ⟨9+i.val,by omega⟩,
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem start (size : L.card = 4) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    ∃ τ : P ↪ P, reprOf {L} τ [7680] ∧ τ x = 9 ∧ τ y = 10 := by
  classical
  let a := (L.equivFinOfCardEq size).trans
    (Equiv.swap (L.equivFinOfCardEq size ⟨x,hx⟩) 0)
  have ax : a ⟨x,hx⟩ = 0 := Equiv.swap_apply_left _ _
  have ay : a ⟨y,hy⟩ ≠ 0 :=
    fun e => ne (congrArg Subtype.val (a.injective (ax.trans e.symm)))
  let b := a.trans (Equiv.swap (a ⟨y,hy⟩) 1)
  have bx : b ⟨x,hx⟩ = 0 := by
    change Equiv.swap _ _ (a ⟨x,hx⟩) = _
    rw [ax,Equiv.swap_apply_of_ne_of_ne (Ne.symm ay) (by decide)]
  have by' : b ⟨y,hy⟩ = 1 := Equiv.swap_apply_left _ _
  let f : Fin 4 ↪ P := b.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ L))
  let rel := f.toEquivRange.symm.trans mark.toEquivRange
  let τ : P ↪ P := rel.extendSubtype.toEmbedding
  have lab (i : Fin 4) : τ (f i) = mark i := by
    change rel.extendSubtype (f i) = mark i
    rw [Equiv.extendSubtype_apply_of_mem rel (f i) ⟨i,rfl⟩]
    change mark (f.toEquivRange.symm (f.toEquivRange i)) = _
    rw [Equiv.symm_apply_apply]
  have atPt (z : ↥L) : τ z.val = mark (b z) := by
    have d : f (b z) = z.val := congrArg Subtype.val (b.symm_apply_apply z)
    exact d ▸ lab (b z)
  have eq : L.map τ = univ.map mark := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨b ⟨w,hw⟩,mem_univ _,(atPt ⟨w,hw⟩).symm⟩
    rw [card_map,card_map,size,card_univ,Fintype.card_fin]
  refine ⟨τ,?_,?_,?_⟩
  · simp only [reprOf,image_singleton,eq]
    decide +kernel
  · exact (atPt ⟨x,hx⟩).trans (congrArg mark bx)
  · exact (atPt ⟨y,hy⟩).trans (congrArg mark by')

end EFL13M33Three.QuadNine
