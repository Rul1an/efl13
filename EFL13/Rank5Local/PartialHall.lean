module
public import EFL13.Rank5Local.SupplyHall
@[expose] public section

namespace EFLSupplyHall
open Finset
variable {X C : Type*} [DecidableEq X] [DecidableEq C]

/-- A partial system of distinct representatives of exactly k points, retaining all required
points. Optional points alone can receive one of the |Y|-k dummy colours. -/
theorem partial_hall (Y R : Finset X) (k : Nat) (pool : X → Finset C)
    (req : R ⊆ Y) (lower : R.card ≤ k) (upper : k ≤ Y.card)
    (cuts : ∀ t ⊆ Y, t.card ≤ (t.biUnion pool).card + (if t ⊆ R then 0 else Y.card-k)) :
    ∃ S, R ⊆ S ∧ S ⊆ Y ∧ S.card = k ∧
        ∀ t : Finset S, t.card ≤ (t.biUnion (fun y => pool y.val)).card := by
  classical
  let opts (x : Y) : Finset (C ⊕ Fin (Y.card-k)) :=
    (pool x.val).disjSum (if x.val ∈ R then ∅ else univ)
  have hall (t : Finset Y) : t.card ≤ (t.biUnion opts).card := by
    let V := t.image Subtype.val
    have eq : V.card = t.card := card_image_of_injective _ Subtype.val_injective
    have sub : V ⊆ Y := by rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact i.property
    have left : V.biUnion pool ⊆ (t.biUnion opts).toLeft := by
      intro c hc
      obtain ⟨x,hx,hc⟩ := mem_biUnion.mp hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_toLeft.mpr (mem_biUnion.mpr ⟨i,hi,inl_mem_disjSum.mpr hc⟩)
    have cut := cuts V sub
    rw [← card_toLeft_add_card_toRight (u := t.biUnion opts)]
    by_cases h : V ⊆ R
    · simp [h,eq] at cut
      exact (cut.trans (card_le_card left)).trans (Nat.le_add_right _ _)
    · obtain ⟨x,hx,opt⟩ := not_subset.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have right : (univ : Finset (Fin (Y.card-k))) ⊆ (t.biUnion opts).toRight := by
        intro j _
        exact mem_toRight.mpr (mem_biUnion.mpr ⟨i,hi,inr_mem_disjSum.mpr (by simp [opt])⟩)
      simp [h,eq] at cut
      exact cut.trans (Nat.add_le_add (card_le_card left) (by simpa using card_le_card right))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  let real := (univ : Finset Y).filter (fun i => (f i).isLeft)
  let dummy := (univ : Finset Y).filter (fun i => ¬(f i).isLeft)
  have total : real.card + dummy.card = Y.card := by
    simpa [real,dummy] using card_filter_add_card_filter_not (s := (univ : Finset Y)) (fun i => (f i).isLeft)
  have bound : dummy.card ≤ Y.card-k := by
    let values := dummy.image f
    have empty : values.toLeft = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_toLeft.mp hc)
      exact (mem_filter.mp hi).2 (by simp [eq])
    have split := card_toLeft_add_card_toRight (u := values)
    rw [empty,card_empty,Nat.zero_add,show values.card = dummy.card from card_image_of_injective _ inj] at split
    simpa [← split] using card_le_univ values.toRight
  have large : k ≤ real.card := by omega
  let W := real.image Subtype.val
  have eqW : W.card = real.card := card_image_of_injective _ Subtype.val_injective
  have required_subset : R ⊆ W := by
    intro x hx
    let i : Y := ⟨x,req hx⟩
    have hi : (f i).isLeft := by
      cases h : f i with
      | inl c => rfl
      | inr j =>
        have bad := mem i
        rw [h] at bad
        simp [opts,i,hx] at bad
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  obtain ⟨S,rs,sw,size⟩ := exists_subsuperset_card_eq required_subset lower (by omega)
  have sy : S ⊆ Y := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sw hx)
    exact i.property
  have real_at (x : S) : ∃ c ∈ pool x.val, f ⟨x.val,sy x.property⟩ = .inl c := by
    obtain ⟨i,hi,hx⟩ := mem_image.mp (sw x.property)
    have id : i = ⟨x.val,sy x.property⟩ := Subtype.ext hx
    cases h : f i with
    | inl c =>
      have hc : c ∈ pool i.val := inl_mem_disjSum.mp (h ▸ mem i)
      exact ⟨c,hx ▸ hc,id ▸ h⟩
    | inr j =>
      have bad := (mem_filter.mp hi).2
      simp [h] at bad
  choose g legal correct using real_at
  refine ⟨S,rs,sy,size,(all_card_le_biUnion_card_iff_existsInjective' _).mpr ⟨g,?_,legal⟩⟩
  intro x y heq
  have same := inj ((correct x).trans ((congrArg Sum.inl heq).trans (correct y).symm))
  exact Subtype.ext (congrArg (fun z : Y => z.val) same)

end EFLSupplyHall
