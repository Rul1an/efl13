module
public import EFL13.PaschDec10.Extract
public import EFL13.SixQuad.Normaal15
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry

def exteriorBlock : Line := (univ : Finset (Fin 6)).map outsideEmb

def projectExterior (e : Equiv.Perm (Fin 13)) (M : Line) : LocalLine :=
  (univ : Finset (Fin 6)).filter (fun i => e (outsidePoint i) ∈ M)

theorem projectExterior_image (e : Equiv.Perm (Fin 13)) (M : Line) :
    ((projectExterior e M).map outsideEmb).map e.toEmbedding = M ∩ exteriorBlock.map e.toEmbedding := by
  ext x
  constructor
  · intro hm
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hm
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_map.mpr
      ⟨outsidePoint i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩⟩
  · intro hx
    obtain ⟨hm,hxmap⟩ := mem_inter.mp hx
    obtain ⟨y,hy,hyx⟩ := mem_map.mp hxmap
    change y ∈ (univ : Finset (Fin 6)).map outsideEmb at hy
    obtain ⟨i,_,hiy⟩ := mem_map.mp hy
    have hix : e (outsidePoint i) = x := (congrArg e hiy).trans hyx
    exact mem_map.mpr ⟨outsidePoint i,mem_map.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hix.symm ▸ hm⟩,rfl⟩,hix⟩

theorem projectExterior_card (e : Equiv.Perm (Fin 13)) (M : Line) :
    (projectExterior e M).card = (M ∩ exteriorBlock.map e.toEmbedding).card := by
  rw [← projectExterior_image,card_map,card_map]

private theorem anchorSpec : ∀ x : Fin 13, x ∈ anchorLine ↔ ∃ i : Fin 5, x = anchorPoint i := by decide

private theorem namedAnchorSpec (e : Equiv.Perm (Fin 13)) (x : Fin 13) :
    x ∈ anchorLine.map e.toEmbedding ↔ ∃ i : Fin 5, x = e (anchorPoint i) := by
  constructor
  · intro hm
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hm
    obtain ⟨i,rfl⟩ := (anchorSpec y).mp hy
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact mem_map.mpr ⟨anchorPoint i,(anchorSpec _).mpr ⟨i,rfl⟩,rfl⟩

/-- A line wholly inside the two blocks is exactly the lift of its exterior
projection and its optional unique anchor. -/
theorem reconstructExtract (e : Equiv.Perm (Fin 13)) (M : Line)
    (sub : M ⊆ anchorLine.map e.toEmbedding ∪ exteriorBlock.map e.toEmbedding)
    (atMostOne : (M ∩ anchorLine.map e.toEmbedding).card ≤ 1) :
    ∃ o : Option (Fin 5), (extractLine (projectExterior e M) o).map e.toEmbedding = M ∧
      ∀ i : Fin 5, e (anchorPoint i) ∈ M ↔ o = some i := by
  let A := M ∩ anchorLine.map e.toEmbedding
  have split : A ∪ (M ∩ exteriorBlock.map e.toEmbedding) = M := by
    ext x
    simp only [A,mem_inter,mem_union]
    exact ⟨fun h => h.elim And.left And.left,fun hx => (mem_union.mp (sub hx)).imp
      (fun a => ⟨hx,a⟩) (fun b => ⟨hx,b⟩)⟩
  rcases A.eq_empty_or_nonempty with none | positive
  · refine ⟨Option.none,?_ ,?_⟩
    · change ((projectExterior e M).map outsideEmb).map e.toEmbedding = M
      rw [projectExterior_image]
      simpa [none] using split
    · intro i
      refine ⟨fun h => ?_,fun h => by contradiction⟩
      have got : e (anchorPoint i) ∈ A :=
        mem_inter.mpr ⟨h,(namedAnchorSpec e _).mpr ⟨i,rfl⟩⟩
      simp [none] at got
  · have c : A.card = 1 := by
      have low := card_pos.mpr positive
      change A.card ≤ 1 at atMostOne
      omega
    obtain ⟨z,az⟩ := card_eq_one.mp c
    have hz : z ∈ A := az ▸ mem_singleton_self z
    obtain ⟨j,hj⟩ := (namedAnchorSpec e _).mp (mem_inter.mp hz).2
    refine ⟨some j,?_ ,?_⟩
    · rw [extractLine,map_insert,projectExterior_image]
      change insert (e (anchorPoint j)) (M ∩ exteriorBlock.map e.toEmbedding) = M
      rw [← hj,← singleton_union,← az,split]
    · intro i
      constructor
      · intro hi
        have b : e (anchorPoint i) ∈ A :=
          mem_inter.mpr ⟨hi,(namedAnchorSpec e _).mpr ⟨i,rfl⟩⟩
        rw [az,mem_singleton,hj] at b
        have h := Sum.inl.inj (Sum.inl.inj (extractBlocks.injective (e.injective b)))
        exact congrArg some h.symm
      · intro eq
        obtain rfl := Option.some.inj eq
        exact hj ▸ (mem_inter.mp hz).1

theorem of_pasch_lines {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (e : Equiv.Perm (Fin 13)) (anchor : anchorLine.map e.toEmbedding ∈ Q)
    (H : Family) (hq : H ⊆ Q)
    (bounded : ∀ M ∈ H, M ⊆ anchorLine.map e.toEmbedding ∪ exteriorBlock.map e.toEmbedding)
    (outside : ∀ M ∈ H, 2 ≤ (M ∩ exteriorBlock.map e.toEmbedding).card)
    (pairCount : (H.filter (fun M => (M ∩ exteriorBlock.map e.toEmbedding).card = 2)).card = 3)
    (tripleCount : (H.filter (fun M => (M ∩ exteriorBlock.map e.toEmbedding).card = 3)).card = 4)
    (a : Fin 5)
    (common : ∀ M ∈ H, (M ∩ exteriorBlock.map e.toEmbedding).card = 2 → e (anchorPoint a) ∈ M) :
    EFL13Completion.Colorable Q := by
  classical
  let L := anchorLine.map e.toEmbedding
  let Y := exteriorBlock.map e.toEmbedding
  let f := projectExterior e
  have dis0 : Disjoint anchorLine exteriorBlock := by decide
  have dis : Disjoint L Y := by simpa [L,Y] using ((Finset.disjoint_map e.toEmbedding).mpr dis0 :
    Disjoint (anchorLine.map e.toEmbedding) (exteriorBlock.map e.toEmbedding))
  have optional (M : Line) (mh : M ∈ H) :
      ∃ o : Option (Fin 5), (extractLine (f M) o).map e.toEmbedding = M ∧
        ∀ i : Fin 5, e (anchorPoint i) ∈ M ↔ o = some i := by
    have ne : M ≠ L := by
      intro q
      have out := outside M mh
      change 2 ≤ (M ∩ Y).card at out
      rw [q,disjoint_iff_inter_eq_empty.mp dis,card_empty] at out
      omega
    exact reconstructExtract e M (bounded M mh) (lin M (hq mh) L anchor ne)
  have f_inj : (↑H : Set Line).InjOn f := by
    intro M mh N nh h
    by_contra ne
    have p : M ∩ Y = N ∩ Y := by
      have orient := congrArg (fun V : LocalLine => (V.map outsideEmb).map e.toEmbedding) h
      simpa [f,projectExterior_image] using orient
    have sub : M ∩ Y ⊆ M ∩ N := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,
      (mem_inter.mp (p ▸ hx)).1⟩
    have b := card_le_card sub
    have c := lin M (hq mh) N (hq nh) ne
    have d := outside M mh
    change 2 ≤ (M ∩ Y).card at d
    omega
  let S := H.image f
  have pre (x : S) : ∃ M ∈ H, f M = x.val := mem_image.mp x.property
  let src (x : S) : Line := (pre x).choose
  have spec (x : S) : src x ∈ H ∧ f (src x) = x.val := (pre x).choose_spec
  let pick (x : S) : Option (Fin 5) := (optional _ (spec x).1).choose
  have picked (x : S) : (extractLine (f (src x)) (pick x)).map e.toEmbedding = src x ∧
      ∀ i : Fin 5, e (anchorPoint i) ∈ src x ↔ pick x = some i :=
    (optional _ (spec x).1).choose_spec
  let anc (M : LocalLine) : Option (Fin 5) := if h : M ∈ S then pick ⟨M,h⟩ else none
  have anc_eq (M : LocalLine) (hm : M ∈ S) : anc M = pick ⟨M,hm⟩ := by simp [anc,hm]
  have sub (M : LocalLine) (hm : M ∈ S) : (extractLine M (anc M)).map e.toEmbedding ∈ Q := by
    rw [anc_eq M hm]
    have eq : f (src ⟨M,hm⟩) = M := (spec ⟨M,hm⟩).2
    have reconstruct := (picked ⟨M,hm⟩).1
    rw [show (extractLine M (pick ⟨M,hm⟩)).map e.toEmbedding = src ⟨M,hm⟩ from
      (congrArg (fun V => (extractLine V (pick ⟨M,hm⟩)).map e.toEmbedding) eq).symm.trans
      reconstruct]
    exact hq (spec ⟨M,hm⟩).1
  have c (k : Nat) :
      (S.filter (fun M => M.card = k)).card = (H.filter (fun M => (M ∩ Y).card = k)).card := by
    have eq : S.filter (fun M => M.card = k) = (H.filter (fun M => (M ∩ Y).card = k)).image f := by
      ext M
      simp only [S,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨N,hn,rfl⟩,ncard⟩
        exact ⟨N,⟨hn,(projectExterior_card e N).symm.trans ncard⟩,rfl⟩
      · rintro ⟨N,⟨hn,ncard⟩,rfl⟩
        exact ⟨⟨N,hn,rfl⟩,(projectExterior_card e N).trans ncard⟩
    rw [eq,card_image_of_injOn]
    exact f_inj.mono (by intro x hx; exact (mem_filter.mp hx).1)
  apply of_local_pasch size lin e S anc _ anchor sub
  refine ⟨a,(c 2).trans pairCount,(c 3).trans tripleCount,?_⟩
  intro M hm m2
  rw [anc_eq M hm]
  apply ((picked ⟨M,hm⟩).2 a).mp
  apply common _ (spec ⟨M,hm⟩).1
  rw [← projectExterior_card,show projectExterior e (src ⟨M,hm⟩) = M from (spec ⟨M,hm⟩).2]
  exact m2

/-- Label a five and six disjoint exterior points by the canonical blocks. -/
theorem place_extract_blocks {L Y : Line} (l5 : L.card = 5) (y6 : Y.card = 6)
    (dis : Disjoint L Y) :
    ∃ e : Equiv.Perm (Fin 13), anchorLine.map e.toEmbedding = L ∧ exteriorBlock.map e.toEmbedding = Y := by
  have l : anchorLine.card = 5 := by decide
  have y : exteriorBlock.card = 6 := by decide
  have dis0 : anchorLine ∩ exteriorBlock = ∅ := by decide
  obtain ⟨e,hl,hy,_⟩ := EFLLeeg15.perm_of_numbers
    (C := (∅ : Line)) (C' := ∅) (l.trans l5.symm) (y.trans y6.symm) rfl
    (by rw [dis0,disjoint_iff_inter_eq_empty.mp dis]) (by simp) (by simp) (by simp)
  exact ⟨e,hl,hy⟩

/-- Exact-family version, with the no-rest-points condition on the seven local
lines made explicit. There is no global rank or line-count assumption. -/
theorem of_induced_pasch {Q : Family} (size : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    {L Y : Line} (lQ : L ∈ Q) (l5 : L.card = 5) (y6 : Y.card = 6) (dis : Disjoint L Y)
    (H : Family) (hq : H ⊆ Q) (inside : ∀ M ∈ H, M ⊆ L ∪ Y)
    (outside : ∀ M ∈ H, 2 ≤ (M ∩ Y).card)
    (pairCount : (H.filter (fun M => (M ∩ Y).card = 2)).card = 3)
    (tripleCount : (H.filter (fun M => (M ∩ Y).card = 3)).card = 4)
    (shared : ∃ x ∈ L, ∀ M ∈ H, (M ∩ Y).card = 2 → x ∈ M) :
    EFL13Completion.Colorable Q := by
  obtain ⟨e,hl,hy⟩ := place_extract_blocks l5 y6 dis
  obtain ⟨x,xl,common⟩ := shared
  obtain ⟨a,ha⟩ := (namedAnchorSpec e x).mp (hl.symm ▸ xl)
  refine of_pasch_lines size lin e (hl.symm ▸ lQ) H hq ?_ ?_ ?_ ?_ a ?_
  · rwa [hl,hy]
  · rwa [hy]
  · rwa [hy]
  · rwa [hy]
  · rw [hy,← ha]
    exact common

/-- Whole-family form of the Pasch predicate. Only its seven contributing
lines need to avoid the remaining two points. -/
theorem of_family_pasch {Q : Family} (size : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    {L Y : Line} (lQ : L ∈ Q) (l5 : L.card = 5) (y6 : Y.card = 6) (dis : Disjoint L Y)
    (pasch : ∃ x ∈ L,
      (Q.filter (fun M => (M ∩ Y).card = 2)).card = 3 ∧
      (Q.filter (fun M => (M ∩ Y).card = 3)).card = 4 ∧
      ∀ M ∈ Q, (M ∩ Y).card = 2 → x ∈ M)
    (inside : ∀ M ∈ Q, (M ∩ Y).card = 2 ∨ (M ∩ Y).card = 3 → M ⊆ L ∪ Y) :
    EFL13Completion.Colorable Q := by
  obtain ⟨x,hx,pairs,triples,common⟩ := pasch
  let H := Q.filter (fun M => (M ∩ Y).card = 2 ∨ (M ∩ Y).card = 3)
  have part (k : Nat) (hk : k = 2 ∨ k = 3) :
      H.filter (fun M => (M ∩ Y).card = k) = Q.filter (fun M => (M ∩ Y).card = k) := by
    ext M
    simp only [H,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2 ▸ hk⟩,h.2⟩
  refine of_induced_pasch size lin lQ l5 y6 dis H
    (fun _ hm => (mem_filter.mp hm).1) ?_ ?_ ?_ ?_ ?_
  · exact fun M hm => inside M (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · intro M hm
    rcases (mem_filter.mp hm).2 with h | h <;> omega
  · simpa only [part 2 (Or.inl rfl)] using pairs
  · simpa only [part 3 (Or.inr rfl)] using triples
  · exact ⟨x,hx,fun M hm => common M (mem_filter.mp hm).1⟩


end EFLPasch
