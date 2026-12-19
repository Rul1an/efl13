module
public import EFL13.TwoFives25.Peel
public import EFL13.PairCompletion
@[expose] public section

namespace EFLTwoFivesM25
open Finset EFL13Geometry EFLTwoFivesOneQuad EFLTwoFivesM23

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

set_option maxHeartbeats 1000000 in
/-- Two fives and one quad with at most seven pair lines in an exact space. -/
theorem colour_of_pairs_le_seven
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 2) (quads : count Q 4 = 1)
    (pairs : count Q 2 ≤ 7) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨apart,e,fs⟩ := normalize_fives lin fives
  let T := Q.image (fun L : Line => L.image e)
  have fT : T.filter (·.card = 5) = {anchorA, anchorB apart} :=
    (image_filter e (· = 5)).trans fs
  have cP : (T.filter (·.card = 4)).card = 1 :=
    congrArg Finset.card (image_filter (Q := Q) e (· = 4)) |>.trans
      ((card_image_of_injective _ (image_injective e.injective)).trans quads)
  obtain ⟨L,hL⟩ := card_eq_one.mp cP
  obtain ⟨lT,l4⟩ := mem_filter.mp (hL ▸ mem_singleton_self L)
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
    (linT _ lT _ qa neA) (linT _ lT _ qb neB)
  have tc : ∀ M ∈ T, M.card ≤ 5 := by
    intro M hm
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    simpa [card_image_of_injective _ e.injective] using cap X hX
  have sk : T.filter (4 ≤ ·.card) = {anchorA, anchorB apart, L} := by
    rw [long_split tc, fT,hL]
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
  have rcap : ∀ M ∈ R, M.card ≤ 5 := by
    intro M hM
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hM
    simpa [card_image_of_injective _ g.injective] using cap X hX
  have rcover : Covers R := by
    intro x y ne
    obtain ⟨a,rfl⟩ := g.surjective x
    obtain ⟨b,rfl⟩ := g.surjective y
    obtain ⟨L,hl,al,bl⟩ := cover a b (fun h => ne (congrArg g h))
    exact ⟨L.image g,mem_image_of_mem _ hl,mem_image_of_mem _ al,mem_image_of_mem _ bl⟩
  have rc (k : ℕ) : count R k = count Q k := by
    rw [count,image_filter g (· = k),card_image_of_injective _ (image_injective g.injective)]
    rfl
  have rshape : long R = model i := skR
  obtain ⟨c,hc⟩ := colour_of_normalized_seven ⟨rsize,image_linear lin g,rcover⟩ rcap
    (by rwa [rc]) (by rwa [rc]) (by rwa [rc]) i rshape
  let mapLine (L : ↥Q) : ↥R := ⟨L.val.image g,mem_image_of_mem _ L.property⟩
  refine ⟨fun L => c (mapLine L),?_⟩
  rintro L M ne ⟨x,hxL,hxM⟩
  apply hc
  · intro he
    exact ne (Subtype.ext (image_injective g.injective (congrArg Subtype.val he)))
  · exact ⟨g x,mem_image_of_mem _ hxL,mem_image_of_mem _ hxM⟩

/-- The exact twenty-five-line length profile has a proper thirteen-colouring. -/
theorem m25_p7_t15_q1_f2_colorable
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p7 : count Q 2 = 7) (_t15 : count Q 3 = 15)
    (q1 : count Q 4 = 1) (f2 : count Q 5 = 2) :
    EFL13Completion.Colorable Q :=
  colour_of_pairs_le_seven Q size lin cover cap f2 q1 (by omega)

end EFLTwoFivesM25
