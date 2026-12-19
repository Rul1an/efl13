module
public import EFL13.M65Table
public import EFL13.CatalogResult
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL65
open EFL68 Finset
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (Shape excess excess_count longLines)

theorem color_four_triples_quad (F : Family) (A : Anchors) (inj : Function.Injective A)
    (member : ∀ i, A i ∈ F) (sized : Sized A)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (others : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) : ∃ c, EFLPairs.Proper F c := by
  have meet : LinearAnchors A := fun i j ne =>
    linear _ (member i) _ (member j) (fun eq => ne (inj eq))
  have large : ∀ j, 3 ≤ anchorSize j := by decide +kernel
  obtain ⟨row,hr,eq⟩ := sharedSet_in_patterns A meet sized
  obtain ⟨m,hm,modelPattern⟩ := model_of_pattern row hr
  have cells : sharedSet A = sharedSet m.lines :=
    eq.symm.trans ((congrArg List.toFinset modelPattern.symm).trans (observedFast_eq m.lines))
  have signatureEq := equal_signature (fun j => (sized j).trans (hm.1 j).symm) meet hm.2.1 cells
  exact colour_of_model F A m hm signatureEq (fun j => ⟨member j,(sized j).symm ▸ large j⟩)
    size linear others

private theorem cap_five (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 65) :
    ∀ L ∈ F, 2 ≤ L.card ∧ L.card ≤ 5 := by
  intro L hl
  refine ⟨size L hl,?_⟩
  have total := excess_count F size linear cover
  have term : excess L ≤ ∑ a ∈ F, excess a := single_le_sum (f := excess) (by intros; omega) hl
  by_contra! h
  have large := Nat.choose_le_choose 2 (show 6 ≤ L.card by omega)
  change 15 ≤ L.card.choose 2 at large
  change L.card.choose 2 - 1 ≤ ∑ a ∈ F, excess a at term
  omega

private theorem line_count (F : Family) (cap : ∀ L ∈ F, 2 ≤ L.card ∧ L.card ≤ 5) :
    F.card = count F 2 + count F 3 + count F 4 + count F 5 := by
  have bounded : ∀ L ∈ F, L.card ∈ range 6 := fun L hl => mem_range.mpr (by have := cap L hl; omega)
  have grouped := card_eq_sum_card_fiberwise bounded
  have zero (k : ℕ) (small : k < 2) : count F k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L hl
    obtain ⟨hF,eq⟩ := mem_filter.mp hl
    have := cap L hF
    omega
  change F.card = ∑ k ∈ range 6, count F k at grouped
  simpa only [sum_range_succ,sum_range_zero, zero 0 (by decide),zero 1 (by decide),
    Nat.add_zero,Nat.zero_add] using grouped

/-- All short-line counts in the two profiles at deficit thirteen. -/
theorem shape_65 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 65) :
    (Shape F 4 1 0 ∧ count F 2 = 60) ∨ (Shape F 2 0 1 ∧ count F 2 = 62) := by
  have listed := EFL13Geometry.listed F size linear cover
  rw [m] at listed
  change EFL13Geometry.counts F ∈ EFL13Profiles.enumerate EFL13Profiles.costs 13 at listed
  have shapes : EFL13Profiles.enumerate EFL13Profiles.costs 13 =
      [[2,0,1,0,0,0,0,0,0,0,0],[4,1,0,0,0,0,0,0,0,0,0]] := by decide +kernel
  rw [shapes] at listed
  simp only [EFL13Geometry.counts,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at listed
  have cap := cap_five F size linear cover m
  have countAll := line_count F cap
  rcases listed with ⟨ht,hq,hf,_⟩ | ⟨ht,hq,hf,_⟩
  · exact Or.inr ⟨⟨ht,hq,hf,cap⟩,by omega⟩
  · exact Or.inl ⟨⟨ht,hq,hf,cap⟩,by omega⟩

private theorem no_length {F : Family} {L : Line} {k : ℕ}
    (empty : count F k = 0) (hl : L ∈ F) : L.card ≠ k := by
  intro eq
  have pos : 0 < (F.filter fun x => x.card = k).card := card_pos.mpr ⟨L, mem_filter.mpr ⟨hl,eq⟩⟩
  change (F.filter fun x => x.card = k).card = 0 at empty
  omega

private theorem color_mixed (F : Family) (linear : Linear F) (profile : Shape F 4 1 0) :
    ∃ c, EFLPairs.Proper F c := by
  obtain ⟨ht,hq,hf,cap⟩ := profile
  let T := F.filter fun L => L.card = 3
  let Q := F.filter fun L => L.card = 4
  have hcard : Fintype.card T = 4 := (Fintype.card_coe T).trans ht
  let e := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨D,single⟩ := card_eq_one.mp (show Q.card = 1 from hq)
  obtain ⟨hd,d4⟩ := mem_filter.mp (show D ∈ Q by rw [single]; simp)
  have atTriple (i : Fin 4) : (e i).val ∈ F ∧ (e i).val.card = 3 := mem_filter.mp (e i).property
  let A (i : Anchor) : Line := if h : i.val < 4 then (e ⟨i.val,h⟩).val else D
  have cardAt : Sized A := by
    intro i
    fin_cases i
    · exact (atTriple 0).2
    · exact (atTriple 1).2
    · exact (atTriple 2).2
    · exact (atTriple 3).2
    · exact d4
  have member : ∀ i, A i ∈ F := by
    intro i
    by_cases h : i.val < 4
    · simpa only [A,dite_eq_left h] using (atTriple ⟨i.val,h⟩).1
    · simpa only [A,dite_eq_right h] using hd
  have inj : Function.Injective A := by
    intro i j eq
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · have eq' : e ⟨i.val,hi⟩ = e ⟨j.val,hj⟩ :=
        Subtype.ext (by simpa only [A,dite_eq_left hi,dite_eq_left hj] using eq)
      exact Fin.ext (congrArg (fun k : Fin 4 => k.val) (e.injective eq'))
    · have eq' : (e ⟨i.val,hi⟩).val = D := by simpa only [A,dite_eq_left hi,dite_eq_right hj] using eq
      have c := (atTriple ⟨i.val,hi⟩).2
      rw [eq'] at c
      omega
    · have eq' : D = (e ⟨j.val,hj⟩).val := by simpa only [A,dite_eq_right hi,dite_eq_left hj] using eq
      have c := (atTriple ⟨j.val,hj⟩).2
      rw [← eq'] at c
      omega
    · exact Fin.ext (by omega)
  apply color_four_triples_quad F A inj member cardAt (fun L hl => (cap L hl).1) linear
  intro L hl big
  have high := (cap L hl).2
  have notFive := no_length hf hl
  rcases (show L.card = 3 ∨ L.card = 4 by omega) with three | fourLen
  · obtain ⟨i,eq⟩ := e.surjective ⟨L,mem_filter.mpr ⟨hl,three⟩⟩
    let j : Anchor := ⟨i.val,by omega⟩
    refine ⟨j,?_⟩
    have small : j.val < 4 := i.isLt
    simpa only [A,dite_eq_left small] using congrArg Subtype.val eq
  · have inQuad : L ∈ Q := mem_filter.mpr ⟨hl,fourLen⟩
    rw [single] at inQuad
    exact ⟨4,(mem_singleton.mp inQuad).symm⟩

/-- Every complete 65-line space on thirteen points is thirteen-line-colourable. -/
theorem color_65 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 65) : ∃ c, EFLPairs.Proper F c := by
  rcases shape_65 F size linear cover m with ⟨mixed,_⟩ | ⟨⟨ht,hq,hf,cap⟩,_⟩
  · exact color_mixed F linear mixed
  · apply EFLThree.Catalog.color_at_most_three F size linear
    let T := F.filter fun L => L.card = 3
    let P := F.filter fun L => L.card = 5
    have sub : longLines F ⊆ T ∪ P := by
      intro L hl
      obtain ⟨hF,big⟩ := mem_filter.mp hl
      have high := (cap L hF).2
      have notFour := no_length hq hF
      rcases (show L.card = 3 ∨ L.card = 5 by omega) with three | five
      · exact mem_union_left _ (mem_filter.mpr ⟨hF,three⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hF,five⟩)
    have bound := card_le_card sub
    have union := card_union_le T P
    change T.card = 2 at ht
    change P.card = 1 at hf
    omega

end EFL65
