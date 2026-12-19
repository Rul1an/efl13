module
public import EFL13.MixedModels
public import EFL13.CatalogResult
@[expose] public section

namespace EFL67
open EFLFour Finset
open EFL70.Catalog (four)
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (Shape excess excess_count longLines)

abbrev Family := EFLPairs.Family 13

/-- All two-point lines are allowed, whether or not they complete the pairs. -/
theorem color_three_triples_quad (F : Family) (A : Fin 4 → Line) (inj : Function.Injective A)
    (member : ∀ i, A i ∈ F) (a : (A 0).card = 3) (b : (A 1).card = 3)
    (c : (A 2).card = 3) (d : (A 3).card = 4)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (others : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) : ∃ k, EFLPairs.Proper F k := by
  have meet (i j : Fin 4) (ne : i ≠ j) : (A i ∩ A j).card ≤ 1 :=
    linear _ (member i) _ (member j) (fun eq => ne (inj eq))
  have mixed : Mixed (A 0) (A 1) (A 2) (A 3) :=
    ⟨a,b,c,d,meet 0 1 (by decide),meet 0 2 (by decide),meet 0 3 (by decide),
     meet 1 2 (by decide),meet 1 3 (by decide),meet 2 3 (by decide)⟩
  obtain ⟨bound,ok⟩ := mixed_code_valid mixed
  obtain ⟨m,eq,shape,cert⟩ := realized_all bound ok
  have same := mixed_signature_eq mixed shape eq.symm
  obtain ⟨e,matched⟩ := perm_of_signature (A 0) (A 1) (A 2) (A 3) m.A m.B m.C m.D same
  exact four_coloured F A (four m.A m.B m.C m.D) (four 0 1 m.c m.d) e matched cert size linear others

private theorem cap_five (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 67) :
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

/-- Exact profile dichotomy obtained from the number of point pairs. -/
theorem shape_67 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 67) :
    (Shape F 3 1 0 ∧ count F 2 = 63) ∨ (Shape F 1 0 1 ∧ count F 2 = 65) := by
  have listed := EFL13Geometry.listed F size linear cover
  rw [m] at listed
  change EFL13Geometry.counts F ∈ EFL13Profiles.enumerate EFL13Profiles.costs 11 at listed
  have shapes : EFL13Profiles.enumerate EFL13Profiles.costs 11 =
      [[1,0,1,0,0,0,0,0,0,0,0],[3,1,0,0,0,0,0,0,0,0,0]] := by decide +kernel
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

private theorem color_mixed (F : Family) (linear : Linear F) (profile : Shape F 3 1 0) :
    ∃ k, EFLPairs.Proper F k := by
  obtain ⟨ht,hq,hf,cap⟩ := profile
  let T := F.filter fun L => L.card = 3
  let Q := F.filter fun L => L.card = 4
  obtain ⟨A,B,C,ab,ac,bc,tr⟩ := card_eq_three.mp (show T.card = 3 from ht)
  obtain ⟨D,single⟩ := card_eq_one.mp (show Q.card = 1 from hq)
  obtain ⟨ha,a3⟩ := mem_filter.mp (show A ∈ T by rw [tr]; simp)
  obtain ⟨hb,b3⟩ := mem_filter.mp (show B ∈ T by rw [tr]; simp)
  obtain ⟨hc,c3⟩ := mem_filter.mp (show C ∈ T by rw [tr]; simp)
  obtain ⟨hd,d4⟩ := mem_filter.mp (show D ∈ Q by rw [single]; simp)
  have ad : A ≠ D := by intro eq; rw [eq] at a3; omega
  have bd : B ≠ D := by intro eq; rw [eq] at b3; omega
  have cd : C ≠ D := by intro eq; rw [eq] at c3; omega
  have injective : Function.Injective (four A B C D) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [four, Ne.symm ab, Ne.symm ac,
      Ne.symm bc, Ne.symm ad, Ne.symm bd, Ne.symm cd]
  have memb : ∀ i, four A B C D i ∈ F := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  refine color_three_triples_quad F (four A B C D) injective memb a3 b3 c3 d4
    (fun L hl => (cap L hl).1) linear ?_
  intro L hl big
  have high := (cap L hl).2
  have notFive := no_length hf hl
  rcases (show L.card = 3 ∨ L.card = 4 by omega) with three | fourLen
  · have inTriple : L ∈ T := mem_filter.mpr ⟨hl,three⟩
    rw [tr] at inTriple
    simp only [mem_insert, mem_singleton] at inTriple
    rcases inTriple with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · have inQuad : L ∈ Q := mem_filter.mpr ⟨hl,fourLen⟩
    rw [single] at inQuad
    exact ⟨3,(mem_singleton.mp inQuad).symm⟩

/-- Every complete 67-line space on thirteen points is thirteen-line-colourable. -/
theorem color_67 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 67) : ∃ k, EFLPairs.Proper F k := by
  rcases shape_67 F size linear cover m with ⟨mixed,_⟩ | ⟨⟨ht,hq,hf,cap⟩,_⟩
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
    change T.card = 1 at ht
    change P.card = 1 at hf
    omega

end EFL67
