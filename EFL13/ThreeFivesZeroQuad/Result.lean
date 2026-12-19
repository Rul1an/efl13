module
public import EFL13.ThreeFivesZeroQuad.Coverage
public import EFL13.PairCompletion
public import EFL13.ThreeFivesZeroQuad.Tree0
public import EFL13.ThreeFivesZeroQuad.Tree1
public import EFL13.ThreeFivesZeroQuad.Tree2
public import EFL13.ThreeFivesZeroQuad.Tree3
@[expose] public section

namespace EFLThreeFivesZeroQuad
open Finset EFL13Geometry EFLMask EFLTwoFivesOneQuad

private theorem image_linear {Q : Family} (lin : Linear Q) (e : Fin 13 ≃ Fin 13) :
    Linear (Q.image (fun L : Line => L.image e)) := by
  intro L lq M mq no
  obtain ⟨U,hu,rfl⟩ := mem_image.mp lq
  obtain ⟨V,hv,rfl⟩ := mem_image.mp mq
  rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
  exact lin U hu V hv (fun eq => no (congrArg _ eq))

private theorem image_filter {Q : Family} (e : Fin 13 ≃ Fin 13) (p : ℕ → Prop) [DecidablePred p] :
    (Q.image (fun L : Line => L.image e)).filter (fun L => p L.card) =
      (Q.filter (fun L => p L.card)).image (fun L : Line => L.image e) := by
  ext L
  constructor
  · intro hm
    obtain ⟨h,hl⟩ := mem_filter.mp hm
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    rw [card_image_of_injective _ e.injective] at hl
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,hl⟩,rfl⟩
  · intro hm
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    obtain ⟨h,pX⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_image_of_mem _ h,by simpa [card_image_of_injective _ e.injective]⟩

private theorem long_split {Q : Family} (cap : ∀ L ∈ Q, L.card ≤ 5) :
    Q.filter (4 ≤ ·.card) = (Q.filter (·.card = 5)) ∪ (Q.filter (·.card = 4)) := by
  ext L
  simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨hQ,h4⟩
    have := cap L hQ
    rcases (show L.card = 5 ∨ L.card = 4 by omega) with h | h
    · exact .inl ⟨hQ,h⟩
    · exact .inr ⟨hQ,h⟩
  · rintro (⟨hQ,hs⟩ | ⟨hQ,hs⟩) <;> exact ⟨hQ,by omega⟩

private theorem core_masks (i : Fin 4) :
    (((cores3 i).map EFLSK.maskSet).toFinset).image mask = (cores3 i).toFinset := by
  revert i
  decide +kernel

private theorem on_rep {Q : Family} (i : Fin 4)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (shape : (Q.filter (4 ≤ ·.card)).image mask = (cores3 i).toFinset) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  fin_cases i
  · exact colour0 size lin shape
  · exact colour1 size lin shape
  · exact colour2 size lin shape
  · exact colour3 size lin shape

private theorem image_trans (X : Line) (e p : Fin 13 ≃ Fin 13) :
    X.image (e.trans p) = (X.image e).image p := by
  rw [image_image]; rfl

set_option maxHeartbeats 1000000 in
/-- Exactly three fives, no quad, all lines at most five, any number of triples
(Claude, 9 december 2026). -/
theorem three_fives_no_quad
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 3) (quads : count Q 4 = 0) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨A,B,C,hAB,hAC,hBC,hf⟩ := card_eq_three.mp fives
  have memf : ∀ X ∈ ({A,B,C} : Family), X ∈ Q ∧ X.card = 5 := fun X hX =>
    mem_filter.mp (hf ▸ hX)
  obtain ⟨aq,a5⟩ := memf A (by simp)
  obtain ⟨bq,b5⟩ := memf B (by simp)
  obtain ⟨cq,c5⟩ := memf C (by simp)
  obtain ⟨apart,e,ea,eb⟩ := normalize_anchors a5 b5 (lin A aq B bq hAB)
  have c'5 : (C.image e).card = 5 := by rw [card_image_of_injective _ e.injective, c5]
  have cA : (C.image e ∩ anchorA).card ≤ 1 := by
    rw [← ea, ← image_inter _ _ e.injective, card_image_of_injective _ e.injective]
    exact lin C cq A aq (Ne.symm hAC)
  have cB : (C.image e ∩ anchorB apart).card ≤ 1 := by
    rw [← eb, ← image_inter _ _ e.injective, card_image_of_injective _ e.injective]
    exact lin C cq B bq (Ne.symm hBC)
  obtain ⟨i,p,hcover⟩ := finite_cover5 apart (C.image e) c'5 cA cB
  let g := e.trans p
  let R := Q.image (fun L : Line => L.image g)
  have skQ : Q.filter (4 ≤ ·.card) = {A,B,C} := by
    ext L
    constructor
    · intro h
      obtain ⟨hL,h4⟩ := mem_filter.mp h
      have c := cap L hL
      have l5 : L.card = 5 := by
        by_contra ne
        have l4 : L.card = 4 := by omega
        have : 0 < count Q 4 := card_pos.mpr ⟨L, mem_filter.mpr ⟨hL,l4⟩⟩
        omega
      rw [← hf]
      exact mem_filter.mpr ⟨hL,l5⟩
    · intro h
      obtain ⟨hq,h5⟩ := memf L h
      exact mem_filter.mpr ⟨hq,by omega⟩
  have skR : R.filter (4 ≤ ·.card) = ((cores3 i).map EFLSK.maskSet).toFinset := by
    rw [image_filter g (4 ≤ ·), skQ, ← hcover]
    simp only [image_insert, image_singleton, g, image_trans, ea, eb]
  have rsize : ∀ M ∈ R, 2 ≤ M.card := by
    intro M hM
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hM
    simpa [card_image_of_injective _ g.injective] using size X hX
  obtain ⟨c,hc⟩ := on_rep i rsize (image_linear lin g) (by rw [skR,core_masks])
  let mapLine (L : ↥Q) : ↥R := ⟨L.val.image g,mem_image_of_mem _ L.property⟩
  refine ⟨fun L => c (mapLine L),?_⟩
  rintro L M ne ⟨x,hxL,hxM⟩
  apply hc
  · intro he
    exact ne (Subtype.ext (image_injective g.injective (congrArg Subtype.val he)))
  · exact ⟨g x,mem_image_of_mem _ hxL,mem_image_of_mem _ hxM⟩

end EFLThreeFivesZeroQuad
