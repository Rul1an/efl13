module
public import EFL13.SkNormalForm
public import EFL13.SkLookup
@[expose] public section

/-! After the normal form for two fives, the skeleton is `F1, F2` and the transported quads; every
quad other than `K1, K2` is one of the 29 candidates. -/
namespace EFLSK
open Finset EFLF3

section Frame
variable {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (cap : ∀ L ∈ Q, L.card ≤ 5)
  {e : Fin 13 ≃ Fin 13}

include cap in
theorem frame_skel {T : Fam} (h5 : (Q.filter (fun L => L.card = 5)).image (·.image e) = T) :
    (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) =
      T ∪ (Q.filter (fun L => L.card = 4)).image (·.image e) := by
  have split : Q.filter (fun L => 4 ≤ L.card) =
      Q.filter (fun L => L.card = 5) ∪ Q.filter (fun L => L.card = 4) := by
    ext L
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨lq, h⟩
      have := cap L lq
      rcases (show L.card = 5 ∨ L.card = 4 by omega) with h | h
      exacts [Or.inl ⟨lq, h⟩, Or.inr ⟨lq, h⟩]
    · rintro (⟨lq, h⟩ | ⟨lq, h⟩) <;> exact ⟨lq, by omega⟩
  rw [split, image_union, h5]

theorem image_mem {p : ℕ → Prop} [DecidablePred p] {X : Finset (Fin 13)}
    (hX : X ∈ (Q.filter (fun L => p L.card)).image (·.image e)) :
    X ∈ Q.image (·.image e) ∧ p X.card := by
  obtain ⟨L, hl, rfl⟩ := mem_image.mp hX
  obtain ⟨lq, pl⟩ := mem_filter.mp hl
  exact ⟨mem_image_of_mem _ lq, by rwa [card_image_of_injective _ e.injective]⟩

include linear in
theorem image_linear : ∀ L ∈ Q.image (·.image e), ∀ M ∈ Q.image (·.image e), L ≠ M → (L ∩ M).card ≤ 1 := by
  intro L' hl' M' hm' ne
  obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
  obtain ⟨M, hm, rfl⟩ := mem_image.mp hm'
  rw [← image_inter _ _ e.injective, card_image_of_injective _ e.injective]
  exact linear L hl M hm (fun eq => ne (congrArg _ eq))

include linear in
/-- A transported quad other than `K1` and `K2` is one of the 29 candidates. -/
theorem frame_cand (h5 : (Q.filter (fun L => L.card = 5)).image (·.image e) = {F1, F2})
    (hk1 : K1 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e))
    (hk2 : K2 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e))
    {X : Finset (Fin 13)} (hX : X ∈ (Q.filter (fun L => L.card = 4)).image (·.image e))
    (x1 : X ≠ K1) (x2 : X ≠ K2) : ∃ m ∈ nfCand, maskSet m = X := by
  have lin := image_linear (e := e) linear
  obtain ⟨xq, cx⟩ := image_mem (p := fun n => n = 4) hX
  have f5 : ∀ F ∈ ({F1, F2} : Fam), F ∈ Q.image (·.image e) ∧ F.card = 5 := fun F hF =>
    image_mem (p := fun n => n = 5) (h5 ▸ hF)
  have ne5 : ∀ F ∈ ({F1, F2} : Fam), X ≠ F := fun F hF eq => by
    have := (f5 F hF).2
    rw [← eq] at this
    omega
  have m1 : F1 ∈ ({F1, F2} : Fam) := by simp
  have m2 : F2 ∈ ({F1, F2} : Fam) := by simp
  exact cand_of_quad cx (lin X xq F1 (f5 F1 m1).1 (ne5 F1 m1)) (lin X xq F2 (f5 F2 m2).1 (ne5 F2 m2))
    (lin X xq K1 (image_mem (p := fun n => n = 4) hk1).1 x1)
    (lin X xq K2 (image_mem (p := fun n => n = 4) hk2).1 x2)

end Frame

/-- Two fives and four quads: the skeleton is carried onto a normal-form certificate. -/
theorem q4_skeleton {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 4) :
    ∃ e : Fin 13 ≃ Fin 13, ∃ c ∈ nfCerts, (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines ∧
      c.lines.card ≤ 6 := by
  obtain ⟨e, h5, hk1, hk2⟩ := normal_form_q4 linear fives quads
  set P := (Q.filter (fun L => L.card = 4)).image (·.image e)
  have cP : P.card = 4 := by rw [card_image_of_injective _ (image_injective e.injective), quads]
  have k21 : K2 ∈ P.erase K1 := mem_erase.mpr ⟨by decide, hk2⟩
  obtain ⟨X, Y, nXY, hXY⟩ := card_eq_two.mp
    (show ((P.erase K1).erase K2).card = 2 by rw [card_erase_of_mem k21, card_erase_of_mem hk1, cP])
  have hP : P = {K1, K2, X, Y} := by rw [← hXY, insert_erase k21, insert_erase hk1]
  have mem : ∀ Z ∈ ({X, Y} : Fam), Z ∈ P ∧ Z ≠ K1 ∧ Z ≠ K2 := fun Z hZ => by
    have := mem_erase.mp (hXY ▸ hZ)
    exact ⟨mem_of_mem_erase this.2, (mem_erase.mp this.2).1, this.1⟩
  obtain ⟨xp, x1, x2⟩ := mem X (by simp)
  obtain ⟨yp, y1, y2⟩ := mem Y (by simp)
  obtain ⟨m, hm, rfl⟩ := frame_cand linear h5 hk1 hk2 xp x1 x2
  obtain ⟨m', hm', rfl⟩ := frame_cand linear h5 hk1 hk2 yp y1 y2
  have xy := image_linear (e := e) linear _ (image_mem (p := fun n => n = 4) xp).1 _
    (image_mem (p := fun n => n = 4) yp).1 nXY
  obtain ⟨c, hc, hs⟩ := lookup m hm m' hm' xy (fun h => nXY (h ▸ rfl))
  have lines : c.lines = {F1, F2} ∪ P := by
    rw [hP]
    ext L
    rcases hs with h | h <;>
    · simp only [Cert.lines, h, List.map_append, nfBase_map, List.mem_toFinset, List.mem_append,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, mem_union, mem_insert, mem_singleton]
      tauto
  refine ⟨e, c, hc, (frame_skel cap h5).trans lines.symm, ?_⟩
  rw [lines]
  have := card_union_le ({F1, F2} : Fam) P
  have : ({F1, F2} : Fam).card ≤ 2 := card_le_two
  omega

end EFLSK

