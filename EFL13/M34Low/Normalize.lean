module
public import EFL13.M34Low.Transport
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

def allEdges (n : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 2

def liftEdges {n : ℕ} (e : Fin n ↪ Fin 13) (G : Finset (Finset (Fin n))) : Family :=
  G.image (Finset.map e)

theorem liftEdges_card {n : ℕ} (e : Fin n ↪ Fin 13) (G : Finset (Finset (Fin n))) :
    (liftEdges e G).card = G.card := card_image_of_injective _ (map_injective e)

theorem liftEdges_incident {n : ℕ} (e : Fin n ↪ Fin 13)
    (G : Finset (Finset (Fin n))) (x : Fin n) :
    incident (liftEdges e G) (e x) = liftEdges e (incidentOn G x) := by
  ext L
  constructor
  · intro l
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp l).1
    have mem : x ∈ p := by simpa using (mem_filter.mp l).2
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,mem⟩,rfl⟩
  · intro l
    obtain ⟨p,hp,rfl⟩ := mem_image.mp l
    obtain ⟨pg,xp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p,pg,rfl⟩,mem_map.mpr ⟨x,xp,rfl⟩⟩

private theorem degrees_sum {P : Family} (gp : PairGraph P) :
    (∑ x : Fin 13, deg P x) = 2 * P.card := by
  have e := EFLShortQuadNine.double_count P (fun _ => 1)
  have every (L : Line) (hl : L ∈ P) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

/-- Order the positive-degree vertices with the degree-four vertices first. -/
theorem normalize_pairs {P : Family} (gp : PairGraph P) (p12 : P.card = 12)
    (max4 : ∀ x : Fin 13, deg P x ≤ 4) (even : ∀ x : Fin 13, deg P x % 2 = 0)
    {h l : ℕ} (hCard : (hubs P).card = h) (sumHL : 2*h + l = 12) :
    ∃ (e : Fin (h+l) ↪ Fin 13) (G : Finset (Finset (Fin (h+l)))),
      G ⊆ allEdges (h+l) ∧ G.card = 12 ∧ liftEdges e G = P ∧
        ∀ x, (incidentOn G x).card = if x.val < h then 4 else 2 := by
  classical
  let B := hubs P
  let L : Line := univ.filter (fun x => deg P x = 2)
  have equival (x : Fin 13) : x ∈ L ↔ deg P x = 2 := by simp [L]
  have summand (x : Fin 13) :
      deg P x = (if x ∈ B then 4 else 0) + (if x ∈ L then 2 else 0) := by
    have m := max4 x
    have ev := even x
    by_cases hB : x ∈ B <;> by_cases hL : x ∈ L
    · have h4 := mem_hubs.mp hB
      have h2 := (equival x).mp hL
      omega
    · simp [hB,hL,mem_hubs.mp hB]
    · simp [hB,hL,(equival x).mp hL]
    · have q : deg P x ≠ 4 := fun e => hB (mem_hubs.mpr e)
      have r : deg P x ≠ 2 := fun e => hL ((equival x).mpr e)
      simp [hB,hL]
      omega
  have total := degrees_sum gp
  rw [p12,sum_congr rfl (fun x _ => summand x),sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at total
  have toB : (univ.filter (· ∈ B) : Line) = B := by ext x; simp
  have toL : (univ.filter (· ∈ L) : Line) = L := by ext x; simp
  rw [toB,toL] at total
  have hb : B.card = h := hCard
  have lCard : L.card = l := by omega
  let bEq : Fin h ≃ ↥B := ((Fintype.equivFin ↥B).trans (finCongr ((Fintype.card_coe B).trans hb))).symm
  let lEq : Fin l ≃ ↥L := ((Fintype.equivFin ↥L).trans (finCongr ((Fintype.card_coe L).trans lCard))).symm
  let emb : Fin h ⊕ Fin l → Fin 13 := Sum.elim (fun x => (bEq x).val) (fun x => (lEq x).val)
  have different (x : Fin h) (y : Fin l) : (bEq x).val ≠ (lEq y).val := by
    have h4 := mem_hubs.mp (bEq x).property
    have h2 := (equival (lEq y).val).mp (lEq y).property
    intro e
    rw [e] at h4
    omega
  have inj : Function.Injective emb := by
    intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg Sum.inl (bEq.injective (Subtype.ext he))
      | inr b => exact (different a b he).elim
    | inr a =>
      cases y with
      | inl b => exact (different b a he.symm).elim
      | inr b => exact congrArg Sum.inr (lEq.injective (Subtype.ext he))
  let e : Fin (h+l) ↪ Fin 13 := finSumFinEquiv.symm.toEmbedding.trans ⟨emb,inj⟩
  have em (x : Fin (h+l)) : deg P (e x) = if x.val < h then 4 else 2 := by
    obtain ⟨i | i,rfl⟩ := finSumFinEquiv.surjective x
    · simp [e,emb,finSumFinEquiv_apply_left,i.isLt,mem_hubs.mp (bEq i).property]
    · simp [e,emb,finSumFinEquiv_apply_right,(equival (lEq i).val).mp (lEq i).property]
  have active (x : Fin 13) (pos : 0 < deg P x) : ∃ i : Fin (h+l), e i = x := by
    have hcases : x ∈ B ∨ x ∈ L := by
      by_contra! no
      have := summand x
      simp [no.1,no.2] at this
      omega
    rcases hcases with hB | hL
    · obtain ⟨i,hi⟩ := bEq.surjective (⟨x,hB⟩ : ↥B)
      exact ⟨finSumFinEquiv (.inl i),by simpa [e,emb] using congrArg Subtype.val hi⟩
    · obtain ⟨i,hi⟩ := lEq.surjective (⟨x,hL⟩ : ↥L)
      exact ⟨finSumFinEquiv (.inr i),by simpa [e,emb] using congrArg Subtype.val hi⟩
  let G := (allEdges (h+l)).filter (fun L => L.map e ∈ P)
  have back : liftEdges e G = P := by
    ext L
    constructor
    · intro hl
      obtain ⟨K,hK,rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hK).2
    · intro hl
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L hl)
      obtain ⟨i,ix⟩ := active x (card_pos.mpr ⟨_,mem_filter.mpr ⟨hl,by simp⟩⟩)
      obtain ⟨j,jy⟩ := active y (card_pos.mpr ⟨_,mem_filter.mpr ⟨hl,by simp⟩⟩)
      have neq : i ≠ j := by intro q; exact ne (ix.symm.trans ((congrArg e q).trans jy))
      have eq : ({i,j} : Finset (Fin (h+l))).map e = {x,y} := by simp [ix,jy]
      exact mem_image.mpr ⟨{i,j},mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair neq⟩,eq.symm ▸ hl⟩,eq⟩
  have pg : G.card = 12 := (liftEdges_card e G).symm.trans (back ▸ p12)
  refine ⟨e,G,filter_subset _ _,pg,back,?_⟩
  intro i
  rw [← liftEdges_card e,← liftEdges_incident,back]
  exact em i

end EFLM34Low
