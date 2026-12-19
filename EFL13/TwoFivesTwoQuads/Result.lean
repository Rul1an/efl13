module
public import EFL13.TwoFivesTwoQuads.Coverage
public import EFL13.TwoFivesTwoQuads.Tree0
public import EFL13.TwoFivesTwoQuads.Tree1
public import EFL13.TwoFivesTwoQuads.Tree2
public import EFL13.TwoFivesTwoQuads.Tree3
public import EFL13.TwoFivesTwoQuads.Tree4
public import EFL13.TwoFivesTwoQuads.Tree5
@[expose] public section

namespace EFLTwoFivesTwoQuads
open Finset EFL13Geometry EFLMask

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

private theorem core_masks (i : Fin 6) :
    (((cores i).map EFLSK.maskSet).toFinset).image mask = (cores i).toFinset := by
  revert i
  decide +kernel

private theorem on_rep {Q : Family} (i : Fin 6)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (shape : (Q.filter (4 ≤ ·.card)).image mask = (cores i).toFinset) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  fin_cases i
  · exact colour0 size lin shape
  · exact colour1 size lin shape
  · exact colour2 size lin shape
  · exact colour3 size lin shape
  · exact colour4 size lin shape
  · exact colour5 size lin shape

set_option maxHeartbeats 1000000 in
/-- Two fives and exactly two quads on thirteen points, with arbitrary triples and pairs. -/
theorem two_fives_two_quads
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 2) (quads : count Q 4 = 2) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨apart,e,fs,kq⟩ := standard_base lin fives quads
  let T := Q.image (fun L : Line => L.image e)
  let P := T.filter (·.card = 4)
  have fT : T.filter (·.card = 5) = {anchorA, anchorB apart} :=
    (image_filter e (· = 5)).trans fs
  have K : baseQuad apart ∈ P := by
    change baseQuad apart ∈ (Q.image (fun L : Line => L.image e)).filter (·.card = 4)
    rw [image_filter e (· = 4)]
    exact kq
  have cP : P.card = 2 :=
    congrArg Finset.card (image_filter (Q := Q) e (· = 4)) |>.trans
      ((card_image_of_injective _ (image_injective e.injective)).trans quads)
  obtain ⟨L,hL⟩ := card_eq_one.mp
    (show (P.erase (baseQuad apart)).card = 1 by rw [card_erase_of_mem K,cP])
  have lP : L ∈ P.erase (baseQuad apart) := hL ▸ mem_singleton_self L
  have nq := (mem_erase.mp lP).1
  obtain ⟨lT,l4⟩ := mem_filter.mp (mem_of_mem_erase lP)
  have linT : Linear T := image_linear lin e
  have qa : anchorA ∈ T := (mem_filter.mp (fT ▸ mem_insert_self _ _)).1
  have qb : anchorB apart ∈ T := (mem_filter.mp (fT ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have neA : L ≠ anchorA := by
    intro eq
    rw [eq] at l4
    exact (by decide : anchorA.card ≠ 4) l4
  have neB : L ≠ anchorB apart := by
    intro eq
    rw [eq] at l4
    exact (by decide : ∀ b : Bool, (anchorB b).card ≠ 4) apart l4
  obtain ⟨i,p,hcover⟩ := finite_cover apart L l4
    (linT _ lT _ qa neA) (linT _ lT _ qb neB) (linT _ lT _ (mem_filter.mp K).1 nq)
  have tc : ∀ M ∈ T, M.card ≤ 5 := by
    intro M hm
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    simpa [card_image_of_injective _ e.injective] using cap X hX
  have sk : T.filter (4 ≤ ·.card) = {anchorA, anchorB apart, baseQuad apart, L} := by
    have pair : P = {baseQuad apart,L} := by rw [← insert_erase K,hL]
    rw [long_split tc, fT]
    change ({anchorA,anchorB apart} : Family) ∪ P = _
    rw [pair]
    ext M
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  let g := e.trans p
  let R := Q.image (fun L : Line => L.image g)
  have eR : R = T.image (fun L : Line => L.image p) := by
    simp [R,T,g,image_image,Function.comp_def]
  have skR : R.filter (4 ≤ ·.card) = ((cores i).map EFLSK.maskSet).toFinset := by
    rw [eR,image_filter p (4 ≤ ·),sk,hcover]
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

end EFLTwoFivesTwoQuads
