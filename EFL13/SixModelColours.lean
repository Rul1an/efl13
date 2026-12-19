module
public import EFL13.SixModelData
public import EFL13.Literal
public import EFL13.Spiegel
@[expose] public section

namespace EFL66

open Finset

def literalRows : List (Line × Point) := [
  ({6,8,11},12), ({6,9,10},11), ({7,8,10},10), ({7,9,11},9), ({8,9,12},6), ({10,11,12},8),
  ({0,1},0), ({0,2},1), ({0,3},2), ({0,4},3), ({0,5},4), ({0,6},5),
  ({0,7},6), ({0,8},7), ({0,9},8), ({0,10},9), ({0,11},10), ({0,12},11),
  ({1,2},12), ({1,3},11), ({1,4},10), ({1,5},9), ({1,6},8), ({1,7},7),
  ({1,8},5), ({1,9},4), ({1,10},6), ({1,11},3), ({1,12},2), ({2,3},10),
  ({2,4},11), ({2,5},8), ({2,6},9), ({2,7},5), ({2,8},4), ({2,9},7),
  ({2,10},3), ({2,11},6), ({2,12},0), ({3,4},12), ({3,5},7), ({3,6},6),
  ({3,7},8), ({3,8},9), ({3,9},5), ({3,10},4), ({3,11},1), ({3,12},3),
  ({4,5},6), ({4,6},7), ({4,7},4), ({4,8},8), ({4,9},2), ({4,10},5),
  ({4,11},0), ({4,12},9), ({5,6},10), ({5,7},12), ({5,8},11), ({5,9},3),
  ({5,10},1), ({5,11},2), ({5,12},5), ({6,7},3), ({6,12},4), ({7,12},1),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem literal_good : EFLLiteral.Valid (models literalIndex) literalRows := by decide +kernel

private theorem midpoint : ∀ c : Point, c - 7*c = 7*c := by decide +kernel

private theorem symmetric_reflects (c a : Point) : EFLReflection.Reflects id (symmetric c a) c := by
  intro x hx
  rcases mem_insert.mp hx with hx | hx
  · subst x
    exact ⟨7*c,by simp [symmetric],(midpoint c).symm⟩
  rcases mem_insert.mp hx with hx | hx
  · subst x
    exact ⟨c-a,by simp [symmetric],rfl⟩
  have hx := mem_singleton.mp hx
  subst x
  exact ⟨a,by simp [symmetric],by simp⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
private theorem centre_count : ∀ i, i ≠ literalIndex →
    ((univ : Finset Anchor).image (centres i)).card = 6 := by decide +kernel

theorem reflections_good (i : Fin 250) (hi : i ≠ literalIndex) :
    (∀ j, EFLReflection.Reflects id (models i j) (centres i j)) ∧
    Function.Injective (centres i) := by
  constructor
  · intro j
    simpa [models,hi] using symmetric_reflects (centres i j) (parameters[i].endpoints j)
  · have eq : ((univ : Finset Anchor).image (centres i)).card = (univ : Finset Anchor).card := by
      rw [centre_count i hi]; decide
    exact fun _ _ h => card_image_iff.mp eq (mem_univ _) (mem_univ _) h

end EFL66
