module
public import EFL13.AllTables
public import EFL13.CatalogResult
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

namespace EFL4Long
open EFLFour Finset
open EFL13Geometry (Linear)
open EFLPairs.Exact13 (longLines)

theorem color_four_named (F : Family) (A : Anchors) (inj : Function.Injective A)
    (anchored : ∀ i, A i ∈ F ∧ 3 ≤ (A i).card)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) :
    ∃ c, EFLPairs.Proper F c := by
  let p := Tuple.sort (fun i => (A i).card)
  let B : Anchors := A ∘ p
  let w := widths (B 0) (B 1) (B 2) (B 3)
  have binj : Function.Injective B := inj.comp p.injective
  have big (i : Fin 4) : B i ∈ F ∧ 3 ≤ (B i).card := anchored (p i)
  have linB : LinearAnchors B := fun i j ne =>
    linear _ (big i).1 _ (big j).1 (fun eq => ne (binj eq))
  have geo : Shape w (signature (B 0) (B 1) (B 2) (B 3)) := geometry_of_anchors linB
  have mono : Monotone (fun i => (B i).card) := Tuple.monotone_sort (fun i => (A i).card)
  have member : w ∈ possibleWidths :=
    widths_mem w (big 0).2 (mono (by decide : (0 : Fin 4) ≤ 1))
      (mono (by decide : (1 : Fin 4) ≤ 2)) (mono (by decide : (2 : Fin 4) ≤ 3)) (total_le geo)
  have allNamed (L : Line) (hl : L ∈ F) (sz : 3 ≤ L.card) : ∃ j, B j = L := by
    obtain ⟨i,hi⟩ := cover L hl sz
    exact ⟨p.symm i,by simpa only [B,Function.comp_apply,p.apply_symm_apply] using hi⟩
  exact coloured_of_realized F B _ binj big size linear allNamed rfl
    (realized_all w member _ (wanted_of_shape geo))

/-- Every linear family on thirteen points with at most four lines longer
than pairs has a proper thirteen-colouring. No pair completion is assumed. -/
theorem color_at_most_four (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (few : (longLines F).card ≤ 4) : ∃ c, EFLPairs.Proper F c := by
  by_cases small : (longLines F).card ≤ 3
  · exact EFLThree.Catalog.color_at_most_three F size linear small
  let T := longLines F
  have hc : Fintype.card T = 4 := by
    rw [Fintype.card_coe]
    change (longLines F).card = 4
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  let A (i : Fin 4) : Line := (e i).val
  apply color_four_named F A (Subtype.val_injective.comp e.injective)
    (fun i => mem_filter.mp (e i).property) size linear
  intro L hl long
  have hT : L ∈ T := mem_filter.mpr ⟨hl,long⟩
  obtain ⟨j,eq⟩ := e.surjective ⟨L,hT⟩
  exact ⟨j,congrArg Subtype.val eq⟩

#check @color_at_most_four
end EFL4Long
