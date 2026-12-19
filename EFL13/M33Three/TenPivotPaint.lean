module
public import Mathlib.Data.Finset.Sort
public import EFL13.M33Three.TenPivotStep
public import EFL13.M33Three.ExtraPaletteFamily

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Finset

/-- A verified fixed palette for an increasing tuple colours the entire physical branch.
The array can be restricted by earlier pivots. -/
theorem from_ordered {core : List Nat} (xs : Array Nat) (ps : List Plan)
    (ok : ∀ p ∈ ps, valid core xs p=true)
    (paint : ∀ g : Fin 4 ↪o Fin xs.size,
      (∀ i j, i ≠ j → (line xs[(g i).val]! ∩ line xs[(g j).val]!).card≤1) →
      ∃ p ∈ ps, ∀ i j, i ≠ j → accepts xs (g i) (g j) p=true) :
    Sol 4 (decoded core) (decoded xs.toList) := by
  classical
  intro D num sub ld P lin sz fixed _ cover
  have indexed (X : D) : ∃ i : Fin xs.size, line xs[i.val]! = X.val := by
    obtain ⟨t,ht,eq⟩ := mem_image.mp (sub X.property)
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    have bound : i<xs.size := by simpa using hi
    exact ⟨⟨i,bound⟩,by simpa [getElem!_pos xs i bound] using (congrArg line et).trans eq⟩
  choose idx physical using indexed
  have inj : Function.Injective idx := fun X Y h => Subtype.ext ((physical X).symm.trans (h ▸ physical Y))
  let I := univ.image idx
  have numI : I.card=4 := by simpa [I,card_image_of_injective _ inj] using num
  let g := I.orderEmbOfFin numI
  have points (i : Fin 4) : ∃ X : D, idx X=g i := by
    obtain ⟨X,_,eq⟩ := mem_image.mp (I.orderEmbOfFin_mem numI i)
    exact ⟨X,eq⟩
  have pre (X : D) : ∃ i, g i=idx X :=
    ⟨(I.orderIsoOfFin numI).symm ⟨idx X,mem_image_of_mem _ (mem_univ X)⟩,
      congrArg Subtype.val ((I.orderIsoOfFin numI).apply_symm_apply _)⟩
  obtain ⟨p,hp,pairs⟩ := paint g (by
    intro i j ne
    obtain ⟨X,hx⟩ := points i
    obtain ⟨Y,hy⟩ := points j
    rw [← hx,← hy,physical X,physical Y]
    exact ld _ X.property _ Y.property (fun e => ne (g.injective
      (hx.symm.trans ((congrArg idx (Subtype.ext e)).trans hy)))))
  have works (X Y : D) (ne : X≠Y) : accepts xs (idx X) (idx Y) p=true := by
    obtain ⟨i,ei⟩ := pre X
    obtain ⟨j,ej⟩ := pre Y
    rw [← ei,← ej]
    exact pairs _ _ (fun h => ne (inj (ei.symm.trans ((congrArg g h).trans ej))))
  have live (X : D) : decide (chosen p (idx X)<13)=true := by
    obtain ⟨i,ei⟩ := pre X
    let j : Fin 4 := if i=0 then 1 else 0
    have ne : i≠j := by by_cases h : i=0 <;> simp [j,h]
    have h := pairs i j ne
    rw [← ei]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  apply colour_of_words (ps:=[p]) (by simpa using ok p hp) idx physical [1] (by change meetWords 1 [1] ≠ 0; decide) _ _ lin sz fixed cover
  · intro X
    simp [pack,live X,Nat.bit]
  · intro X Y ne _
    simp [pack,works X Y ne,Nat.bit]
end EFL13M33Three.TenPivot
