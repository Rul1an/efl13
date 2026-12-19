module
public import EFL13.HighNine.NineGeometry
@[expose] public section

namespace EFLOuterNine
open Finset EFL13Geometry EFL13RankSixCatalogue
open EFLOuter (mask bit_mask mask_injective img img_mask pf pf_injective)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def long (Q : Family) : Family := Q.filter (fun L => 3 ≤ L.card)
def triples (Q : Family) : Family := Q.filter (fun L => L.card = 3)
def quads (Q : Family) : Family := Q.filter (fun L => L.card = 4)

private theorem paired_mem {α β : Type} {p : α → β → Bool} {as : List α} {bs : List β}
    (h : NFKernel.paired p as bs = true) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, p a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [NFKernel.paired] at h
    | cons b bs =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b,by simp,h₁⟩
      · obtain ⟨v,hv,ok⟩ := ih h₂ ha
        exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

private theorem selected (meet : Bool) (T : Family) (six : T.card = 6) (lin : Linear T)
    (can : ∀ L ∈ T, mask L ∈ cands meet) :
    ∃ ms ∈ Q6Kernel.choose 0 6 [] (cands meet), ms.toFinset = T.image mask := by
  let C := T.image mask
  let ms := (cands meet).filter (fun m => decide (m ∈ C))
  have hs : ms.Sublist (cands meet) := List.filter_sublist
  have nod : (cands meet).Nodup := by cases meet <;> decide
  have nd : ms.Nodup := nod.sublist hs
  have eq : ms.toFinset = C := by
    ext m
    simp only [ms,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hm
      obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
      exact ⟨can L hL,hm⟩
  have len : ms.length = 6 := by
    have e := List.toFinset_card_of_nodup nd
    rw [eq,show C = T.image mask from rfl,card_image_of_injective _ mask_injective,six] at e
    exact e.symm
  have comp : ms.Pairwise (fun a b => NFKernel.pairMask 0 a b = true) := by
    apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) _ nd
    intro a b ha hb ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp (eq ▸ List.mem_toFinset.mpr ha)
    obtain ⟨M,hM,rfl⟩ := mem_image.mp (eq ▸ List.mem_toFinset.mpr hb)
    exact pair_bridge L M (lin L hL M hM (fun e => ne (congrArg mask e)))
  have live := Q6Kernel.choose_mem 0 hs [] comp (by simp)
  simp only [List.reverse_nil,List.nil_append,len] at live
  exact ⟨ms,live,eq⟩

private theorem match_rep (D : Family) (ms : List Nat) (w : Nat × Nat)
    (d : D.image mask = ms.toFinset) (ok : check representatives ms w = true) :
    ∃ (i : Nat) (hi : i < representatives.length) (e : Equiv.Perm (Fin 13)),
      D = (EFLLeeg15.sk representatives[i]).map (EFLLeeg15.lineEmb e) := by
  simp only [check, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨hi,surj⟩,forward,back⟩ := ok
  let e : Equiv.Perm (Fin 13) := Equiv.ofBijective (pf w.2)
    (Finite.injective_iff_bijective.mp (pf_injective surj))
  let rep := representatives[w.1]
  have get : representatives.getD w.1 [] = rep := by
    simp [rep,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [get] at forward back
  have equal : (rep.map (img w.2)).toFinset = ms.toFinset := by
    ext a
    exact ⟨fun ha => List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp forward _ (List.mem_toFinset.mp ha))),
      fun ha => List.mem_toFinset.mpr (List.contains_iff_mem.mp
        (List.all_eq_true.mp back _ (List.mem_toFinset.mp ha)))⟩
  have image : ((EFLLeeg15.sk rep).map (EFLLeeg15.lineEmb e)).image mask =
      (rep.map (img w.2)).toFinset := by
    ext a
    simp only [mem_image,mem_map,EFLLeeg15.mem_sk,List.mem_toFinset,List.mem_map]
    have img_eq (r : Nat) (hr : r ∈ rep) :
        img w.2 r = mask (EFLLeeg15.lineEmb e (EFLLeeg15.ofMask r)) := by
      have small := masksFit rep (List.getElem_mem hi) r hr
      calc
        img w.2 r = img w.2 (mask (EFLLeeg15.ofMask r)) := congrArg _ (mask_ofMask small).symm
        _ = _ := img_mask _ e.toEmbedding (fun _ => rfl) _
    constructor
    · rintro ⟨_,⟨_,⟨r,hr,rfl⟩,rfl⟩,rfl⟩
      exact ⟨r,hr,img_eq r hr⟩
    · rintro ⟨r,hr,rfl⟩
      refine ⟨EFLLeeg15.lineEmb e (EFLLeeg15.ofMask r), ⟨_,⟨r,hr,rfl⟩,rfl⟩, ?_⟩
      exact (img_eq r hr).symm
  refine ⟨w.1,hi,e,Finset.image_injective mask_injective ?_⟩
  rw [d,image,equal]

private theorem class_records (i : Nat) (hi : i < representatives.length) :
    ∃ rows : List Row, checksPairs rows = true ∧ checksColors rows = true ∧
      long (family rows) = EFLLeeg15.sk representatives[i] := by
  change i < 3 at hi
  interval_cases i
  · exact ⟨col0,lit0.1,lit0.2,(show long (family col0) = EFLLeeg15.sk representatives[0]! by decide)⟩
  · exact ⟨col1,lit1.1,lit1.2,(show long (family col1) = EFLLeeg15.sk representatives[1]! by decide)⟩
  · exact ⟨col2,lit2.1,lit2.2,(show long (family col2) = EFLLeeg15.sk representatives[2]! by decide)⟩

private theorem class_colour {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (i : Nat) (hi : i < representatives.length)
    (same : long Q = EFLLeeg15.sk representatives[i]) : EFL13Completion.Colorable Q := by
  obtain ⟨rows, pair, ink, skel⟩ := class_records i hi
  have same' : long Q = long (family rows) := same.trans skel.symm
  have sub : Q ⊆ family rows := by
    intro L hL
    by_cases large : 3 ≤ L.card
    · have h : L ∈ long Q := mem_filter.mpr ⟨hL,large⟩
      rw [same'] at h
      exact (mem_filter.mp h).1
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show L.card = 2 by have := size L hL; omega)
    obtain ⟨M, hM, hx, hy⟩ := (pairs_sound pair).2 x y ne
    have inc : ({x,y} : Line) ⊆ M := insert_subset hx (singleton_subset_iff.mpr hy)
    by_cases big : 3 ≤ M.card
    · have h : M ∈ long (family rows) := mem_filter.mpr ⟨hM,big⟩
      rw [← same'] at h
      have hne : ({x,y} : Line) ≠ M := by
        intro e
        rw [← e,card_pair ne] at big
        omega
      have mm := lin _ hL M (mem_filter.mp h).1 hne
      rw [inter_eq_left.mpr inc,card_pair ne] at mm
      omega
    · have e := eq_of_subset_of_card_le inc (by rw [card_pair ne]; omega)
      rwa [e]
  obtain ⟨c, proper⟩ := colors_sound ink
  refine ⟨fun L => c ⟨L.val,sub L.property⟩, ?_⟩
  intro L M ne meet
  exact proper _ _ (fun h => ne (Subtype.ext (congrArg (fun x : ↥(family rows) => x.val) h))) meet

theorem colour_of_map {Q R : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (e : Equiv.Perm (Fin 13)) (hm : Q.map (EFLLeeg15.lineEmb e) = R) :
    (∀ L ∈ R, 2 ≤ L.card) ∧ Linear R := by
  rw [← hm]
  constructor
  · intro L hl
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hl
    rw [EFLLeeg15.card_lineEmb]
    exact size A ha
  · intro L hl M hm ne
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hl
    obtain ⟨B,hb,rfl⟩ := mem_map.mp hm
    rw [EFLLeeg15.inter_lineEmb,EFLLeeg15.card_lineEmb]
    exact lin A ha B hb (fun e => ne (congrArg _ e))

theorem from_map {Q R : Family} (e : Equiv.Perm (Fin 13))
    (hm : Q.map (EFLLeeg15.lineEmb e) = R) (h : EFL13Completion.Colorable R) :
    EFL13Completion.Colorable Q := by
  apply colorable_of_permFamily e
  have eq : permFamily e Q = Q.map (EFLLeeg15.lineEmb e) := by
    ext L
    simp [permFamily,mem_map,EFLLeeg15.lineEmb_apply]
  rwa [eq,hm]

theorem normalized (meet : Bool) (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (six : (triples Q).card = 6)
    (quadr : quads Q = {quadA,quadB meet}) (bounded : ∀ L ∈ triples Q, L ⊆ lower) :
    EFL13Completion.Colorable Q := by
  let T := triples Q
  have trlin : Linear T := fun L hL M hM ne => lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne
  have inA : quadA ∈ quads Q := quadr ▸ mem_insert_self _ _
  have inB : quadB meet ∈ quads Q := quadr ▸ mem_insert_of_mem (mem_singleton_self _)
  have can : ∀ L ∈ T, mask L ∈ cands meet := by
    intro L hL
    obtain ⟨lq,l3⟩ := mem_filter.mp hL
    refine candidate_mem meet l3 (bounded L hL) ?_ ?_
    · apply lin L lq quadA (mem_filter.mp inA).1
      intro e
      rw [e,(mem_filter.mp inA).2] at l3
      omega
    · apply lin L lq (quadB meet) (mem_filter.mp inB).1
      intro e
      rw [e,(mem_filter.mp inB).2] at l3
      omega
  obtain ⟨ms, hm, msEq⟩ := selected meet T six trlin can
  have checked : NFKernel.paired (fun ms => check representatives (anchors meet ++ ms))
      (Q6Kernel.choose 0 6 [] (cands meet)) (wits meet) = true := by
    cases meet
    · exact covers0
    · exact covers1
  obtain ⟨w,_,valid⟩ := paired_mem checked hm
  have split : long Q = quads Q ∪ T := by
    ext L
    simp only [long,quads,T,triples,mem_filter,mem_union]
    constructor
    · rintro ⟨lq,large⟩
      have ceiling := cap L lq
      by_cases c4 : L.card = 4
      · exact Or.inl ⟨lq,c4⟩
      · exact Or.inr ⟨lq,by omega⟩
    · rintro (⟨lq,h⟩ | ⟨lq,h⟩) <;> exact ⟨lq,by omega⟩
  have anchorImage : (quads Q).image mask = (anchors meet).toFinset := by
    rw [quadr]
    cases meet <;> decide
  have eq : (long Q).image mask = (anchors meet ++ ms).toFinset := by
    rw [split,image_union,anchorImage,List.toFinset_append,msEq]
  obtain ⟨i,hi,e,he⟩ := match_rep (long Q) (anchors meet ++ ms) w eq valid
  let R := Q.map (EFLLeeg15.lineEmb e.symm)
  obtain ⟨sr,lr⟩ := colour_of_map size lin e.symm (show Q.map (EFLLeeg15.lineEmb e.symm) = R from rfl)
  apply from_map e.symm (show Q.map (EFLLeeg15.lineEmb e.symm) = R from rfl)
  apply class_colour sr lr i hi
  change (Q.map (EFLLeeg15.lineEmb e.symm)).filter (fun L => 3 ≤ L.card) = _
  rw [EFLLeeg15.filter_map_lineEmb _ _ (fun n => 3 ≤ n)]
  change (long Q).map (EFLLeeg15.lineEmb e.symm) = _
  rw [he,EFLLeeg15.map_lineEmb_symm]

end EFLOuterNine
