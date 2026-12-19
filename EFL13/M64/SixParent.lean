module
public import EFL13.SixResult
@[expose] public section

namespace EFL64Parents
open Finset EFL66
open EFL13Geometry (Linear)
private def reorderPrefix (p : EFL68.Anchor → EFL68.Anchor) : Anchor → Anchor :=
  Fin.lastCases (Fin.last 5) (fun j => (p j).castSucc)

private theorem reorderPrefix_injective {p : EFL68.Anchor → EFL68.Anchor}
    (inj : Function.Injective p) : Function.Injective (reorderPrefix p) := by
  intro a
  refine Fin.lastCases ?_ (fun u => ?_) a
  · intro b
    refine Fin.lastCases (fun _ => rfl) (fun v => ?_) b
    simp only [reorderPrefix,Fin.lastCases_last,Fin.lastCases_castSucc]
    intro h
    exact (Fin.castSucc_ne_last _ h.symm).elim
  · intro b
    refine Fin.lastCases ?_ (fun v => ?_) b
    · simp only [reorderPrefix,Fin.lastCases_last,Fin.lastCases_castSucc]
      intro h
      exact (Fin.castSucc_ne_last _ h).elim
    · simp [reorderPrefix,inj.eq_iff]

/-- A geometric six-triple prefix matches one of the checked models, even in the presence
of a seventh long line. No hypothesis that the prefix spans the whole family is needed. -/
theorem six_parent (F : EFL66.Family) (A : Anchors) (inj : Function.Injective A)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3) (linear : Linear F) :
    ∃ (i : Fin 250) (p : Anchor → Anchor) (_ : Function.Injective p) (e : Equiv.Perm Point),
      ∀ j x, e x ∈ models i (p j) ↔ x ∈ A j := by
  let firstFive : EFL68.Anchors := fun j => A j.castSucc
  have prefixLinear : EFL68.LinearAnchors firstFive := fun j k ne =>
    linear _ (anchored _).1 _ (anchored _).1 (fun eq => ne (Fin.castSucc_injective _ (inj eq)))
  have prefixCard (j) : (firstFive j).card = 3 := (anchored _).2
  obtain ⟨row,hr,pattern⟩ := EFL68.sharedSet_in_patterns firstFive prefixLinear prefixCard
  obtain ⟨i,p,pInj,hp⟩ := EFL68.exists_base_reorder_of_pattern row hr
  let B : EFL68.Anchors := (EFL68.base[i] : EFL68.Model).lines
  have Bgood : (EFL68.base[i] : EFL68.Model).Good := EFL68.base_good i
  have Breorder : ((EFL68.base[i] : EFL68.Model).reorder p).Good := Bgood.reorder pInj
  have support : EFL68.sharedSet firstFive = EFL68.sharedSet (B ∘ p) := by
    rw [← pattern,← hp,EFL68.observed_eq]
    rfl
  have cells := EFL68.equal_signature (fun j => (prefixCard j).trans (Breorder.1 j).symm)
    prefixLinear Breorder.2.1 support
  obtain ⟨e,matchKind⟩ := EFLVenn.perm_of_counts (EFL68.kind firstFive) (EFL68.kind (B ∘ p)) cells
  have first (j : EFL68.Anchor) (x : Point) : e x ∈ B (p j) ↔ x ∈ A j.castSucc := by
    change e x ∈ (B ∘ p) j ↔ x ∈ firstFive j
    rw [← EFL68.bit_kind (B ∘ p),← EFL68.bit_kind firstFive,matchKind]
  let T : Line := (A (Fin.last 5)).map e.toEmbedding
  have Tsize : T.card = 3 := by
    change ((A (Fin.last 5)).map e.toEmbedding).card = 3
    rw [card_map]
    exact (anchored (Fin.last 5)).2
  have pull (j : EFL68.Anchor) : (A j.castSucc).map e.toEmbedding = B (p j) := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa using (first j y).symm
  have Tlinear (j : EFL68.Anchor) : (T ∩ B j).card ≤ 1 := by
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective pInj j
    rw [← pull]
    change (((A (Fin.last 5)).map e.toEmbedding) ∩ ((A k.castSucc).map e.toEmbedding)).card ≤ 1
    rw [← map_inter,card_map]
    exact linear _ (anchored _).1 _ (anchored _).1 (fun eq =>
      Fin.castSucc_ne_last k (inj eq).symm)
  obtain ⟨r,hr⟩ := EFL66.covered i T Tsize Tlinear
  obtain ⟨f,matchExtra⟩ := point_perm hr
  have membership (j : Anchor) (x : Point) :
      e x ∈ append B T (reorderPrefix p j) ↔ x ∈ A j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [reorderPrefix,Fin.lastCases_last,append_last]
      simp [T]
    · simpa only [reorderPrefix,Fin.lastCases_castSucc,append_castSucc] using first k x
  exact ⟨r.1, orders r.2 ∘ reorderPrefix p,
    (orders_injective r.2).comp (reorderPrefix_injective pInj), e.trans f,
    fun j x => (matchExtra (e x) (reorderPrefix p j)).trans (membership j x)⟩

/-- Certificates are in the parent numbering; the seventh triple is an arbitrary
compatible actual subset of the thirteen points. -/
def TransportedSevenCoverage : Prop :=
  ∀ (i : Fin 250) (T : Line), T.card = 3 →
    (∀ j, (T ∩ models i j).card ≤ 1) →
    ∃ (S : Fin 7 → Line) (g : Equiv.Perm Point) (rows : List (Line × Point)), EFLLiteral.Valid S rows ∧
      ∀ j x, g x ∈ S j ↔ x ∈ (Fin.lastCases T (models i) : Fin 7 → Line) j

theorem seven_of_transported (certificate : TransportedSevenCoverage) (F : EFL66.Family)
    (A : Fin 7 → Line) (inj : Function.Injective A)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, EFLPairs.Proper F c := by
  let pre (j : Fin 6) := A j.castSucc
  obtain ⟨i,p,pi,e,matchPre⟩ := six_parent F pre (inj.comp (Fin.castSucc_injective _))
    (fun j => anchored j.castSucc) linear
  let T := (A (Fin.last 6)).map e.toEmbedding
  have ts : T.card = 3 := by simpa [T] using (anchored (Fin.last 6)).2
  have pull (j : Fin 6) : (pre j).map e.toEmbedding = models i (p j) := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa using (matchPre j y).symm
  have compat (j : Fin 6) : (T ∩ models i j).card ≤ 1 := by
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective pi j
    rw [← pull]
    unfold T
    rw [← map_inter,card_map]
    exact linear _ (anchored _).1 _ (anchored k.castSucc).1
      (fun h => Fin.castSucc_ne_last k (inj h).symm)
  obtain ⟨Smodel,g,rows,cert,matchModel⟩ := certificate i T ts compat
  let re : Fin 7 → Fin 7 := Fin.lastCases (Fin.last 6) (fun j : Fin 6 => (p j).castSucc)
  have onto : Function.Surjective re := by
    intro j
    refine Fin.lastCases ⟨Fin.last 6,rfl⟩ (fun t => ?_) j
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective pi t
    exact ⟨k.castSucc,by simp [re]⟩
  apply EFLLiteral.transfer F A (Smodel ∘ re) (e.trans g) rows (EFLLiteral.reorder Smodel rows re onto cert)
    _ (fun j => ⟨(anchored j).1,(anchored j).2.ge⟩) size linear cover
  intro j x
  apply (matchModel (re j) (e x)).trans
  refine Fin.lastCases ?_ (fun u => ?_) j
  · simp only [re,Fin.lastCases_last]
    simp [T]
  · simpa [re,pre] using matchPre u x

/-- Certificates are in the parent numbering; the seventh triple is an arbitrary
compatible actual subset of the thirteen points. -/
def SevenCoverage : Prop :=
  ∀ (i : Fin 250) (T : Line), T.card = 3 →
    (∀ j, (T ∩ models i j).card ≤ 1) →
    ∃ rows, EFLLiteral.Valid (Fin.lastCases T (models i) : Fin 7 → Line) rows

theorem seven_of_coverage (certificate : SevenCoverage) (F : EFL66.Family)
    (A : Fin 7 → Line) (inj : Function.Injective A)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, EFLPairs.Proper F c := by
  apply seven_of_transported _ F A inj anchored size linear cover
  intro i T ts compat
  obtain ⟨rows,h⟩ := certificate i T ts compat
  exact ⟨_,Equiv.refl _,rows,h,fun _ _ => Iff.rfl⟩

open EFLPairs (Proper)
open EFL13Geometry (Covers)
open EFLPairs.Exact13 (excess excess_count)
theorem rank_three_64_of_coverage (certificate : SevenCoverage) (F : EFL66.Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (num : F.card = 64)
    (cap : ∀ L ∈ F, L.card ≤ 3) : ∃ c, Proper F c := by
  let T := F.filter fun L => L.card = 3
  have total := excess_count F size linear cover
  have eq : (∑ L ∈ F, excess L) = T.card * 2 := by
    calc
      _ = ∑ L ∈ F, (if L.card = 3 then 2 else 0) := by
        apply sum_congr rfl
        intro L hl
        have lo := size L hl
        have hi := cap L hl
        rcases (show L.card = 2 ∨ L.card = 3 by omega) with two | three
        · simp [excess,two]
        · simp [excess,three]
      _ = _ := by rw [← sum_filter]; simp [T]
  have hcard : Fintype.card T = 7 := by
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A (j : Fin 7) : Line := (e j).val
  apply seven_of_coverage certificate F A (Subtype.val_injective.comp e.injective)
    (fun j => mem_filter.mp (e j).property) size linear
  intro L hl long
  have hi := cap L hl
  have hT : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
  obtain ⟨j,eq⟩ := e.surjective ⟨L,hT⟩
  exact ⟨j,congrArg Subtype.val eq⟩

end EFL64Parents
