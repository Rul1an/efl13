module
public import EFL13.SixModelData
public import EFL13.SixModelColours
public import EFL13.FivePackings
public import EFL13.FiveTable
public import EFL13.TwoDeficit
@[expose] public section

namespace EFL66
open Finset
open EFLPairs
open EFL13Geometry (Linear Covers)
open EFLPairs.Exact13 (excess excess_count)

abbrev Family := EFLPairs.Family 13

private theorem from_reflections (F : Family) (A S : Anchors) (c : Anchor → Point)
    (permutation : Equiv.Perm Point) (matchLine : ∀ i x, permutation x ∈ S i ↔ x ∈ A i)
    (reflects : ∀ i, EFLReflection.Reflects id (S i) (c i)) (distinct : Function.Injective c)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, Proper F c := by
  classical
  let idx (L : Line) : Anchor := if h : ∃ j, A j = L then h.choose else 0
  have named {L : Line} (h : ∃ j, A j = L) : A (idx L) = L := by
    simpa only [idx, dite_eq_left h] using h.choose_spec
  let centre (L : Line) : Point := c (idx L)
  refine ⟨EFLReflection.color permutation centre,
    EFLReflection.proper_of_reflections F permutation permutation.injective centre size linear ?_ ?_⟩
  · intro L member long x hx
    have line := named (cover L member long)
    have memModel (p : Point) : permutation p ∈ S (idx L) ↔ p ∈ L := by
      simpa only [line] using matchLine (idx L) p
    obtain ⟨y,hy,partner⟩ := reflects (idx L) (permutation x) ((memModel x).mpr hx)
    exact ⟨permutation.symm y,(memModel _).mp (by simpa using hy),by simpa [centre] using partner⟩
  · intro L lf M mf ll mm x _ _ fixL fixM
    have eq : centre L = centre M := (sub_eq_iff_eq_add.mp fixL).trans (sub_eq_iff_eq_add.mp fixM).symm
    exact (named (cover L lf ll)).symm.trans ((congrArg A (distinct eq)).trans (named (cover M mf mm)))

private theorem model_transfer (F : Family) (A : Anchors) (i : Fin 250) (p : Anchor → Anchor)
    (inj : Function.Injective p)
    (permutation : Equiv.Perm Point)
    (matched : ∀ j x, permutation x ∈ models i (p j) ↔ x ∈ A j)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, Proper F c := by
  by_cases eq : i = literalIndex
  · subst i
    exact EFLLiteral.transfer F A (models literalIndex ∘ p) permutation literalRows
      (EFLLiteral.reorder _ _ p (Finite.surjective_of_injective inj) literal_good) matched
      (fun j => ⟨(anchored j).1,(anchored j).2.ge⟩) size linear cover
  · obtain ⟨reflect,distinct⟩ := reflections_good i eq
    exact from_reflections F A (models i ∘ p) (centres i ∘ p) permutation matched
      (fun j => reflect (p j)) (distinct.comp inj) size linear cover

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

def ExtensionCoverage : Prop :=
  ∀ (i : Fin 54) (T : Line), T.card = 3 →
    (∀ j, (T ∩ (EFL68.base[i] : EFL68.Model).lines j).card ≤ 1) →
    ∃ r : Choice, observed (append (EFL68.base[i] : EFL68.Model).lines T) =
      observed (choose r)

theorem six_triples_of_coverage (certificate : ExtensionCoverage) (F : Family) (A : Anchors) (inj : Function.Injective A)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, Proper F c := by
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
  obtain ⟨r,hr⟩ := certificate i T Tsize Tlinear
  obtain ⟨f,matchExtra⟩ := point_perm hr
  have membership (j : Anchor) (x : Point) :
      e x ∈ append B T (reorderPrefix p j) ↔ x ∈ A j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [reorderPrefix,Fin.lastCases_last,append_last]
      simp [T]
    · simpa only [reorderPrefix,Fin.lastCases_castSucc,append_castSucc] using first k x
  exact model_transfer F A r.1 (orders r.2 ∘ reorderPrefix p)
    ((orders_injective r.2).comp (reorderPrefix_injective pInj)) (e.trans f)
    (fun j x => (matchExtra (e x) (reorderPrefix p j)).trans (membership j x)) anchored size linear cover

/-- The exact rank-three profile with 66 lines: six triples and sixty pairs. -/
theorem rank_three_66_of_coverage (certificate : ExtensionCoverage) (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (num : F.card = 66)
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
  have hcard : Fintype.card T = 6 := by
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A (j : Anchor) : Line := (e j).val
  apply six_triples_of_coverage certificate F A (Subtype.val_injective.comp e.injective)
    (fun j => mem_filter.mp (e j).property) size linear
  intro L hl long
  have hi := cap L hl
  have hT : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
  obtain ⟨j,eq⟩ := e.surjective ⟨L,hT⟩
  exact ⟨j,congrArg Subtype.val eq⟩

end EFL66
