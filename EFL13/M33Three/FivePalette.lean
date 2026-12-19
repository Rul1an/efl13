module
public import EFL13.M33Three.FiveShape

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

theorem inPalette {i : Point} (h : i.val < 9) : i ∈ palette := by
  have all : ∀ j : Fin 13, j.val < 9 → j ∈ palette := by decide +kernel
  exact all i h

theorem sevenLeft (ht : T ∈ tri Q) (ct : c ∈ T) (dc : degree Q c = 2)
    (low : ∀ L ∈ core Q T, (g L).val < 9) (lk : k.val < 9)
    (free : ∀ L ∈ core Q T, (L ∩ T).Nonempty → g L ≠ k) :
    ∃ P : Line, P.card = 7 ∧ ∀ x, avail Q T c g k x ⊆ P := by
  let D := insert k ((through (core Q T) c).image g)
  have size := rowCount ht ct
  obtain ⟨L,eq⟩ := card_eq_one.mp (show (through (core Q T) c).card = 1 by omega)
  obtain ⟨h,m⟩ := mem_filter.mp (show L ∈ through (core Q T) c by rw [eq];simp)
  have ne := free L h ⟨c,mem_inter.mpr ⟨m,ct⟩⟩
  have two : D.card = 2 := by simp [D,eq,ne.symm]
  have sub : D ⊆ palette := by
    unfold D
    rw [eq,image_singleton]
    exact insert_subset (inPalette lk) (singleton_subset_iff.mpr (inPalette (low _ h)))
  refine ⟨palette \ D,?_,?_⟩
  · rw [card_sdiff_of_subset sub,two,show palette.card = 9 by decide]
  intro x i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨a,fun e => b (mem_union_left _ e)⟩
end EFL13M33Three.TriFive
