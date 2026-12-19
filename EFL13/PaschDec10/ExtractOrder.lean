module
public import EFL13.PaschDec10.ExtractLocal
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry

/-- Order a four-element family so that the elements satisfying p come first. -/
theorem orderFour {α : Type} (T : Finset α) (card : T.card = 4) (p : α → Prop)
    [DecidablePred p] :
    ∃ (V : Fin 4 ≃ ↥T) (k : Fin 5), ∀ i : Fin 4, p (V i).val ↔ i.val < k.val := by
  classical
  let V₀ : Fin 4 ≃ ↥T := (Finset.equivFinOfCardEq card).symm
  let B : Finset (Fin 4) := univ.filter (fun i => p (V₀ i).val)
  have bd : B.card ≤ 4 := by simpa using card_le_univ B
  let A : Fin B.card ≃ ↥B := (Finset.equivFinOfCardEq rfl).symm
  let head (i : Fin B.card) : Fin 4 := ⟨i.val,i.isLt.trans_le bd⟩
  let dest (i : Fin B.card) : Fin 4 := (A i).val
  have hi : Function.Injective head := fun x y e => Fin.ext (congrArg (fun z : Fin 4 => z.val) e)
  have di : Function.Injective dest := fun x y e => A.injective (Subtype.ext e)
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair head dest hi di
  refine ⟨r.trans V₀,⟨B.card,by omega⟩,?_⟩
  intro i
  change p (V₀ (r i)).val ↔ i.val < B.card
  have eq : p (V₀ (r i)).val ↔ r i ∈ B := by simp [B]
  rw [eq]
  constructor
  · intro hm
    let j := A.symm ⟨r i,hm⟩
    have d : dest j = r i := congrArg Subtype.val (A.apply_symm_apply ⟨r i,hm⟩)
    have e : head j = i := r.injective ((hr j).trans d)
    exact (congrArg (fun z : Fin 4 => z.val) e) ▸ j.isLt
  · intro h
    let j : Fin B.card := ⟨i.val,h⟩
    have e : head j = i := Fin.ext rfl
    have b : dest j ∈ B := (A j).property
    rw [← hr j,e] at b
    exact b

/-- Include the common anchor as position zero in a partial labelling. -/
theorem extendAnchors (a : Fin 5) (f : Fin 4 → Option (Fin 5))
    (distinct : ∀ i j b, f i = some b → f j = some b → i = j)
    (away : ∀ i, f i ≠ some a) :
    ∃ r : Equiv.Perm (Fin 5), r 0 = a ∧ ∀ i j, f i = some j → r i.succ = j := by
  let label : Fin 5 → Option (Fin 5) := Fin.cases (some a) f
  have inj : ∀ i j b, label i = some b → label j = some b → i = j := by
    intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · intro j
      refine Fin.cases ?_ (fun v => ?_) j
      · intro _ _ _
        rfl
      · intro b h0 hv
        change some a = some b at h0
        change f v = some b at hv
        rw [← Option.some.inj h0] at hv
        exact (away v hv).elim
    · intro j
      refine Fin.cases ?_ (fun v => ?_) j
      · intro b hu h0
        change some a = some b at h0
        change f u = some b at hu
        rw [← Option.some.inj h0] at hu
        exact (away u hu).elim
      · intro b hu hv
        exact congrArg Fin.succ (distinct u v b hu hv)
  obtain ⟨r,hr⟩ := extendPartial label inj
  exact ⟨r,hr 0 a rfl,fun i j h => hr i.succ j h⟩

end EFLPasch
