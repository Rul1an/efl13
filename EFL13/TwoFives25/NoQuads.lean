module
public import EFL13.TwoFives25.Peel
public import EFL13.TwoFives24
@[expose] public section

namespace EFL13Pencils
open Finset EFL13Geometry
variable {Q : Family}

/-- Two five-point lines, no quads and at most seven pairs allow thirteen colours. -/
theorem two_fives_at_most_seven_pairs (g : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (pairs : count Q 2 ≤ 7) (q0 : count Q 4 = 0) (f2 : count Q 5 = 2) :
    EFL13Completion.Colorable Q := by
  let F := Q.filter (·.card = 5)
  let T := Q.filter (·.card = 3)
  obtain ⟨A,B,ab,skeleton⟩ := card_eq_two.mp (show F.card = 2 from f2)
  have am : A ∈ F := by rw [skeleton]; simp
  have bm : B ∈ F := by rw [skeleton]; simp
  obtain ⟨aQ,a5⟩ := mem_filter.mp am
  obtain ⟨bQ,b5⟩ := mem_filter.mp bm
  let O := (univ : Line) \ (A ∪ B)
  have o4 : O.card ≤ 4 := by
    have e := card_union_add_card_inter A B
    have bl := g.linear _ aQ _ bQ ab
    change (univ \ (A ∪ B)).card ≤ 4
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨X,oX,_,x4⟩ := exists_subsuperset_card_eq (subset_univ O) o4 (by decide : 4 ≤ (univ : Line).card)
  have triples : Col T 11 := four_points g (filter_subset _ _) (fun L l => (mem_filter.mp l).2) x4 (by
    intro L l
    obtain ⟨lQ,c3⟩ := mem_filter.mp l
    have a := g.linear _ lQ _ aQ (fun e => by rw [e,a5] at c3; contradiction)
    have b := g.linear _ lQ _ bQ (fun e => by rw [e,b5] at c3; contradiction)
    by_contra miss
    have incl : L ⊆ (L ∩ A) ∪ (L ∩ B) := by
      intro z zl
      by_cases za : z ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨zl,za⟩)
      by_cases zb : z ∈ B
      · exact mem_union_right _ (mem_inter.mpr ⟨zl,zb⟩)
      exact (miss ⟨z,mem_inter.mpr ⟨zl,oX (mem_sdiff.mpr ⟨mem_univ _,by simp [za,zb]⟩)⟩⟩).elim
    have bound := (card_le_card incl).trans (card_union_le _ _)
    omega)
  have nonpairs : Col (T ∪ F) 13 := join triples (own (le_of_eq f2))
  suffices col : Col Q 13 by
    obtain ⟨c,hc,gc⟩ := col
    refine ⟨fun L => ⟨c L.val,hc _ L.property⟩,?_⟩
    rintro L M ne ⟨x,xl,xm⟩ eq
    exact gc _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩
      (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H,sub,badH,_,high⟩ := EFLCritical.critical_core Q bad
  by_cases noPair : (EFLTwoFivesM25.pairLines H).Nonempty
  · have bound : (EFLTwoFivesM25.pairLines H).card ≤ 7 :=
      (card_le_card (filter_subset_filter _ sub)).trans pairs
    obtain ⟨x,y,ne,hl,d⟩ := EFLTwoFivesM25.light_weighted_edge
      (H := EFLTwoFivesM25.pairLines H) (F := EFLTwoFivesM25.fivePoints Q)
      (fun _ hm => (mem_filter.mp hm).2) bound (EFLTwoFivesM25.fivePoints_large g.linear f2) noPair
    have hm := (mem_filter.mp hl).1
    have b := EFLTwoFivesM25.weighted_neighbors ⟨g.size,g.linear,g.complete⟩ cap sub ne hm d
    have nbrEq : EFLCritical.neighbors H {x,y} = EFLF3.nbrs H {x,y} := by
      ext M
      simp [EFLCritical.neighbors,EFLF3.nbrs,mem_erase,and_assoc,and_comm]
    have hi := high _ hm
    rw [nbrEq] at hi
    omega
  apply badH (EFLCritical.restrict _ nonpairs)
  intro L l
  have c2 : L.card ≠ 2 := by
    intro eq
    exact noPair ⟨L,mem_filter.mpr ⟨l,eq⟩⟩
  have c4 : L.card ≠ 4 := by
    intro eq
    have h : 0 < (Q.filter (fun K => K.card = 4)).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨sub l,eq⟩⟩
    change 0 < count Q 4 at h
    omega
  have := cap _ (sub l)
  have := g.size _ (sub l)
  change L ∈ T ∪ F
  by_cases three : L.card = 3
  · exact mem_union_left _ (mem_filter.mpr ⟨sub l,three⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨sub l,by omega⟩)

/-- The exact twenty-six-line length profile with two fives and no quads. -/
theorem m26_p7_t17_q0_f2_colorable
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p7 : count Q 2 = 7) (_t17 : count Q 3 = 17)
    (q0 : count Q 4 = 0) (f2 : count Q 5 = 2) :
    EFL13Completion.Colorable Q :=
  two_fives_at_most_seven_pairs ⟨size,lin,cover⟩ cap (by omega) q0 f2

end EFL13Pencils
