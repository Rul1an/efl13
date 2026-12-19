module
public import EFL13.Rank5Local.StarRecolor
public import EFL13.PaschDec10.Choice
public import EFL13.PaschDec10.ExtractFamily
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry

/-- Pull the six-point colouring through the geometric projection for a family of actual lines. -/
theorem six_actual_named {Q : Family} (size : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5)
    (e : Equiv.Perm (Fin 13)) (anchor : anchorLine.map e.toEmbedding ∈ Q)
    (H : Family) (hq : H ⊆ Q)
    (bounded : ∀ M ∈ H, M ⊆ anchorLine.map e.toEmbedding ∪ exteriorBlock.map e.toEmbedding)
    (outside : ∀ M ∈ H, 2 ≤ (M ∩ exteriorBlock.map e.toEmbedding).card) :
    EFL13Completion.Colorable Q ∨ ∃ cy, EFLSupplyRecolor.Proper H cy := by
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

  have sz (M : LocalLine) (hm : M ∈ S) : 2 ≤ M.card ∧ M.card ≤ 5 := by
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hm
    rw [show (f N).card = (N ∩ Y).card from projectExterior_card e N]
    exact ⟨outside _ hn,(card_le_card inter_subset_left).trans (cap N (hq hn))⟩
  rcases Choice.six_or_thirteen size lin e S anc sz anchor sub with done | ⟨k,ok⟩
  · exact Or.inl done
  right
  refine ⟨fun M => k (f M), ?_⟩
  intro M hm N hn ne meet
  have sm : f M ∈ S := mem_image_of_mem f hm
  have sn : f N ∈ S := mem_image_of_mem f hn
  apply ok _ sm _ sn (fun q => ne (f_inj hm hn q))
  obtain ⟨x,xm,xn⟩ := Finset.not_disjoint_iff.mp meet
  rcases mem_union.mp (bounded M hm xm) with xl | xo
  · have specA : ∀ j : Fin 13, j ∈ anchorLine → ∃ i : Fin 5, j = anchorPoint i := by decide
    obtain ⟨j,hj,hx⟩ := mem_map.mp xl
    obtain ⟨i,rfl⟩ := specA j hj
    have xeq : e (anchorPoint i) = x := hx
    have get (T : Line) (ht : T ∈ H) (xt : x ∈ T) : anc (f T) = some i := by
      have hs : f T ∈ S := mem_image_of_mem f ht
      rw [anc_eq _ hs]
      apply ((picked ⟨f T,hs⟩).2 i).mp
      have eq : src ⟨f T,hs⟩ = T := f_inj (spec _).1 ht (spec _).2
      simpa only [eq,xeq] using xt
    exact Or.inr ⟨i,get M hm xm,get N hn xn⟩
  · obtain ⟨j,hj,hx⟩ := mem_map.mp xo
    obtain ⟨v,_,rfl⟩ := mem_map.mp hj
    have xeq : e (outsidePoint v) = x := hx
    refine Or.inl (Finset.not_disjoint_iff.mpr ⟨v, ?_, ?_⟩)
    · apply mem_filter.mpr
      exact ⟨mem_univ _,xeq.symm ▸ xm⟩
    · apply mem_filter.mpr
      exact ⟨mem_univ _,xeq.symm ▸ xn⟩

open LL EFLSupplyReserve
/-- Fixed actual exterior points already give either a global colouring or a proper
local colouring on exactly the family used by the supply interface. -/
theorem six_actual {F : Family} (g : Space F) (cap : ∀ M ∈ F, M.card ≤ 5)
    {L : LL.Line} (hl : L ∈ F) (l5 : L.card = 5)
    {u v : P} (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v) :
    EFL13Completion.Colorable F ∨ ∃ cy, EFLSupplyRecolor.Proper (hy F L u v) cy := by
  classical
  let Y : LL.Line := univ \ insert u (insert v L)
  have sizeY : Y.card = 6 := by
    simp [Y,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem,hu,hv,uv,l5]
  have dis : Disjoint L Y := by
    apply Finset.disjoint_left.mpr
    intro x xl xy
    exact (mem_sdiff.mp xy).2 (mem_insert_of_mem (mem_insert_of_mem xl))
  obtain ⟨e,hl',hy'⟩ := place_extract_blocks l5 sizeY dis
  have inside {M : LL.Line} (hm : M ∈ hy F L u v) : M \ L = M ∩ Y := by
    obtain ⟨_,_,um,vm⟩ := mem_filter.mp hm
    ext x
    simp only [mem_sdiff,mem_inter,Y,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨xm,nl⟩
      exact ⟨xm,fun h => h.elim (fun q => um (q ▸ xm)) (fun h => h.elim (fun q => vm (q ▸ xm)) nl)⟩
    · rintro ⟨xm,no⟩
      exact ⟨xm,fun xl => no (Or.inr (Or.inr xl))⟩
  apply six_actual_named g.size g.linear cap e (hl'.symm ▸ hl) (hy F L u v)
  · intro M hm
    exact (mem_filter.mp (mem_filter.mp hm).1).1
  · rw [hl',hy']
    intro M hm x xm
    by_cases xl : x ∈ L
    · exact mem_union_left _ xl
    · have h := mem_sdiff.mpr ⟨xm,xl⟩
      exact mem_union_right _ (mem_inter.mp (inside hm ▸ h)).2
  · rw [hy']
    intro M hm
    rw [← inside hm]
    obtain ⟨hp,ne,_,_⟩ := mem_filter.mp hm
    exact (mem_filter.mp hp).2.resolve_left ne

end EFLPasch
