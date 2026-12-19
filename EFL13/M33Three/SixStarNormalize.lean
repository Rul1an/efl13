module
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import EFL13.Outer.OuterCore
public import EFL13.M33Three.OutsideIncidence
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace SixTripleStar
open EFLOuter EFL13Geometry EFL13M33Three.Outside Finset

abbrev Slot := Option (Fin 6 × Fin 2)
def address : Slot → Fin 13
  | none => 0
  | some (i,j) => ⟨1 + 2*i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
def template (i : Fin 6) : EFL13Geometry.Line :=
  {0, address (some (i,0)), address (some (i,1))}
private theorem inject_address : Function.Injective address := by decide +kernel
private theorem template_three : ∀ i, (template i).card = 3 := by decide +kernel

/-- The twelve noncentral points of a full triple star form six disjoint pairs. -/
theorem six_start {Q : Family} (lin : Linear Q) (p : Fin 13) (six : degree Q p = 6) :
    Placed Q (List.replicate 10 3) 6 226717406910180155924487 := by
  classical
  let D := (tri Q).filter (p ∈ ·)
  have sizeD : D.card = 6 := six
  let pick : Fin 6 ≃ ↥D := (Finset.equivFinOfCardEq sizeD).symm
  have info (A : ↥D) : A.val ∈ Q ∧ A.val.card = 3 ∧ p ∈ A.val := by
    obtain ⟨triA,pA⟩ := mem_filter.mp A.property
    exact ⟨(mem_filter.mp triA).1,(mem_filter.mp triA).2,pA⟩
  have two (i : Fin 6) : ((pick i).val.erase p).card = 2 := by
    rw [card_erase_of_mem (info _).2.2,(info _).2.1]
  let ends (i : Fin 6) : Fin 2 ≃ ↥((pick i).val.erase p) := (Finset.equivFinOfCardEq (two i)).symm
  let v : Slot → Fin 13 := fun s => match s with
    | none => p
    | some (i,j) => (ends i j).val
  have inj : Function.Injective v := by
    intro s t eq
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some b =>
        obtain ⟨i,j⟩ := b
        exact False.elim ((mem_erase.mp (ends i j).property).1 eq.symm)
    | some a =>
      obtain ⟨i,j⟩ := a
      cases t with
      | none => exact False.elim ((mem_erase.mp (ends i j).property).1 eq)
      | some b =>
        obtain ⟨k,l⟩ := b
        change (ends i j).val = (ends k l).val at eq
        have ik : i = k := by
          by_contra neq
          have diff : (pick i).val ≠ (pick k).val := fun e => neq (pick.injective (Subtype.ext e))
          have dis := EFL13M33Three.punctured_disjoint lin p (info (pick i)).1 (info (pick k)).1
            (info _).2.2 (info _).2.2 diff
          exact disjoint_left.mp dis (ends i j).property (eq ▸ (ends k l).property)
        subst k
        have jl : j = l := (ends i).injective (Subtype.ext eq)
        subst l
        rfl
  let geom := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by decide⟩)
  let τ : Fin 13 ↪ Fin 13 := geom.symm.toEmbedding.trans ⟨address,inject_address⟩
  have label (s : Slot) : τ (v s) = address s := by
    change address (geom.symm (geom s)) = _
    rw [geom.symm_apply_apply]
  have mapped (i : Fin 6) : (pick i).val.map τ = template i := by
    apply Eq.symm
    apply eq_of_subset_of_card_le _ (by rw [card_map,(info _).2.1,template_three])
    have center : (0 : Fin 13) ∈ (pick i).val.map τ := by
      change address none ∈ _
      rw [← label none]
      exact mem_map_of_mem τ (info (pick i)).2.2
    have other (j : Fin 2) : address (some (i,j)) ∈ (pick i).val.map τ :=
      label (some (i,j)) ▸ mem_map_of_mem τ (mem_erase.mp (ends i j).property).2
    exact insert_subset center (insert_subset (other 0) (singleton_subset_iff.mpr (other 1)))
  refine ⟨τ,D,fun L hL => (info ⟨L,hL⟩).1,?_,?_⟩
  · have eq : D.image (fun L => EFLOuter.mask (L.map τ)) = univ.image (fun i => EFLOuter.mask (template i)) := by
      ext n
      constructor
      · rintro hn
        obtain ⟨L,hL,rfl⟩ := mem_image.mp hn
        obtain ⟨i,hi⟩ := pick.surjective ⟨L,hL⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg EFLOuter.mask ((mapped i).symm.trans (congrArg (fun A : ↥D => A.val.map τ) hi))⟩
      · intro hn
        obtain ⟨i,_,rfl⟩ := mem_image.mp hn
        exact mem_image.mpr ⟨_,(pick i).property,congrArg EFLOuter.mask (mapped i)⟩
    rw [eq]
    decide +kernel
  · intro k
    by_cases hk : k = 3
    · subst k
      have all : D.filter (fun L => L.card = 3) = D := filter_true_of_mem (fun L hl => (info ⟨L,hl⟩).2.1)
      rw [all,sizeD]
      decide
    · have h : D.filter (fun L => L.card = k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro L hl
        obtain ⟨ld,lk⟩ := mem_filter.mp hl
        exact hk (lk.symm.trans (info ⟨L,ld⟩).2.1)
      simp [h,Ne.symm hk]
end SixTripleStar
