module
public import EFL13.TriplePencils
public import EFL13.M20.Telling
public import EFL13.PairCompletion
@[expose] public section

namespace EFL13Pencils
open Finset EFL13Geometry
variable {Q : Family}

private theorem degree_budget (g : LL.Space Q) (x : Fin 13) :
    2 * (LL.thru Q x).card ≤ 12 + (LL.thru (Q.filter (·.card = 2)) x).card := by
  let S := LL.thru Q x
  have b : ∑ _L ∈ S, 2 ≤ ∑ L ∈ S, ((L.card - 1) + (if L.card = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro L h
    have := g.size L (LL.mem_thru.mp h).1
    split_ifs <;> omega
  have i := EFLLeeg15.graadL (⟨g.size,g.linear,g.complete⟩ : EFLLeeg15.Lineair Q) x
  change (∑ L ∈ S, (L.card - 1)) = 12 at i
  rw [sum_add_distrib,i,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at b
  simpa [S,LL.thru,filter_filter,and_comm] using b

theorem few_pairs_have_low_degree (g : LL.Space Q) (few : count Q 2 ≤ 4)
    {L : Line} (hl : L ∈ Q) (size : L.card = 2) : (EFLCritical.neighbors Q L).card ≤ 12 := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
  let P := Q.filter (·.card = 2)
  have both : (LL.thru P x ∩ LL.thru P y).card ≤ 1 := card_le_one.mpr (by
    intro M hm N hn
    obtain ⟨a,b⟩ := mem_inter.mp hm
    obtain ⟨c,d⟩ := mem_inter.mp hn
    exact g.eq (mem_filter.mp (LL.mem_thru.mp a).1).1 (mem_filter.mp (LL.mem_thru.mp c).1).1 xy
      (LL.mem_thru.mp a).2 (LL.mem_thru.mp b).2 (LL.mem_thru.mp c).2 (LL.mem_thru.mp d).2)
  have pn := card_le_card (show LL.thru P x ∪ LL.thru P y ⊆ P from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have pi := card_union_add_card_inter (LL.thru P x) (LL.thru P y)
  have cx := degree_budget g x
  have cy := degree_budget g y
  change 2 * _ ≤ 12 + (LL.thru P x).card at cx
  change 2 * _ ≤ 12 + (LL.thru P y).card at cy
  change P.card ≤ 4 at few
  have inc : EFLCritical.neighbors Q {x,y} ⊆
      (LL.thru Q x).erase {x,y} ∪ (LL.thru Q y).erase {x,y} := by
    intro M hm
    obtain ⟨h,z,hz⟩ := mem_filter.mp hm
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨zz,zm⟩ := mem_inter.mp hz
    rcases mem_insert.mp zz with rfl|a
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,zm⟩⟩)
    · obtain rfl := mem_singleton.mp a
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,zm⟩⟩)
  have n := (card_le_card inc).trans (card_union_le _ _)
  have a : {x,y} ∈ LL.thru Q x := mem_filter.mpr ⟨hl,by simp⟩
  have b : {x,y} ∈ LL.thru Q y := mem_filter.mpr ⟨hl,by simp⟩
  rw [card_erase_of_mem a, card_erase_of_mem b] at n
  have := card_pos.mpr ⟨_,a⟩
  have := card_pos.mpr ⟨_,b⟩
  omega

/-- Two five-point lines, no quads and at most four pairs allow thirteen colours. -/
theorem two_fives_few_pairs (g : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (pairs : count Q 2 ≤ 4) (q0 : count Q 4 = 0) (f2 : count Q 5 = 2) :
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
  apply badH (EFLCritical.restrict _ nonpairs)
  intro L l
  have c2 : L.card ≠ 2 := by
    intro eq
    have hi := high L l
    have low := few_pairs_have_low_degree g pairs (sub l) eq
    have n : EFLCritical.neighbors H L ⊆ EFLCritical.neighbors Q L := by
      intro M m
      obtain ⟨ml,hit⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ml).1,sub (mem_erase.mp ml).2⟩,hit⟩
    have := card_le_card n
    omega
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

end EFL13Pencils
