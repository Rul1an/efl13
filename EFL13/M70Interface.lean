module
public import EFL13.ThreeDeficit
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFL70
open EFLPairs.Exact13 Finset
open EFL13Geometry (Linear Covers)

abbrev Point := Fin 13
abbrev Line := Finset Point
abbrev Family := Finset Line

/-- The four labelled triples of a 70-line family and their exact coverage of long lines. -/
theorem four_at_70 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : Covers F) (m : F.card = 70) :
    ∃ (A : Fin 4 → Line), Function.Injective A ∧ (∀ i, A i ∈ F ∧ (A i).card = 3) ∧
      ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L := by
  classical
  obtain ⟨ht,hq,hp,cap⟩ := shape_70 F size linear cover m
  let T := F.filter fun L => L.card = 3
  have hcard : Fintype.card T = 4 := (Fintype.card_coe T).trans ht
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A (i : Fin 4) : Line := (e i).val
  refine ⟨A,Subtype.val_injective.comp e.injective,fun i => mem_filter.mp (e i).property,?_⟩
  have absent (k : ℕ) (zero : EFL13Geometry.count F k = 0) (L : Line) (hl : L ∈ F) : L.card ≠ k := by
    intro eq
    have nonempty : (F.filter fun x => x.card = k).Nonempty := ⟨L,mem_filter.mpr ⟨hl,eq⟩⟩
    have pos := card_pos.mpr nonempty
    change (F.filter fun x => x.card = k).card = 0 at zero
    omega
  intro L hl big
  have bound := (cap L hl).2
  have four := absent 4 hq L hl
  have five := absent 5 hp L hl
  have inside : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
  obtain ⟨i,eq⟩ := e.surjective ⟨L,inside⟩
  exact ⟨i,congrArg Subtype.val eq⟩

end EFL70
