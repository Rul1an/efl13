module
public import EFL13.M26One.TripleMatching
public import EFL13.ThreeFives25.Graph
public import EFL13.M20.Telling
public import EFL13.TriplePencils
public import EFL13.PairCompletion
@[expose] public section

namespace EFLM26OneQuad
open Finset EFL13Geometry EFLThreeFivesM25

private def pairs (G : Family) : Family := G.filter (·.card = 2)

private theorem near {G : Family} {x y : Fin 13} :
    y ∈ around G x ↔ y ≠ x ∧ ({x,y} : Line) ∈ G := by simp [around]

private theorem incidence_sum {G : Family} (gp : PairGraph G) :
    (∑ x : Fin 13, deg G x) = 2 * G.card := by
  have e := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

theorem light_pair {G : Family} (gp : PairGraph G) (few : G.card ≤ 5)
    (pop : G.Nonempty) :
    ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ G ∧ deg G x / 2 + deg G y / 2 ≤ 2 := by
  by_contra! no
  have large {x y : Fin 13} (h : y ∈ around G x) : 2 < deg G x / 2 + deg G y / 2 :=
    no x y (near.mp h).1.symm (near.mp h).2
  obtain ⟨L,hL⟩ := pop
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L hL)
  have largeEdge := large (near.mpr ⟨ne.symm,hL⟩)
  obtain ⟨hub,hHub⟩ : ∃ z, 4 ≤ deg G z := by
    by_cases h : 4 ≤ deg G x
    · exact ⟨x,h⟩
    · exact ⟨y,by omega⟩
  have max5 : deg G hub ≤ 5 := (card_le_card (filter_subset _ _)).trans few
  have lower (z : Fin 13) (hz : z ∈ around G hub) : 2 ≤ deg G z := by
    have := large hz
    omega
  have minSum := sum_le_sum (f := fun _ : Fin 13 => 2) (g := deg G) lower
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_around gp] at minSum
  have small := sum_le_sum_of_subset (subset_univ (insert hub (around G hub))) (f := deg G)
  rw [sum_insert (by simp [around]),incidence_sum gp] at small
  omega

private theorem degrees_in_subfamily {Q H : Family} (g : EFLLeeg15.Lineair Q)
    (sub : H ⊆ Q) (x : Fin 13) :
    2 * deg H x ≤ 12 + deg (pairs H) x := by
  have total := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at total
  have bound : (∑ L ∈ incident H x, (L.card - 1)) ≤ 12 := by
    rw [← total]
    exact sum_le_sum_of_subset (filter_subset_filter _ sub)
  have lower : (∑ _L ∈ incident H x, 2) ≤
      ∑ L ∈ incident H x, ((L.card - 1) + (if L.card = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro L hL
    have lo := g.size L (sub (mem_filter.mp hL).1)
    split_ifs <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id, mul_comm] at lower
  have eq : ((incident H x).filter (·.card = 2)) = incident (pairs H) x := by
    simp [incident,pairs,filter_filter,and_comm]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,eq] at lower
  change 2 * deg H x ≤ _ + deg (pairs H) x at lower
  omega

private theorem neighbors_pair {H : Family} {x y : Fin 13}
    (line : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card + 2 ≤ deg H x + deg H y := by
  have inc : EFLCritical.neighbors H {x,y} ⊆
      (incident H x).erase {x,y} ∪ (incident H y).erase {x,y} := by
    intro L hL
    obtain ⟨er,z,hz⟩ := mem_filter.mp hL
    obtain ⟨zxy,zL⟩ := mem_inter.mp hz
    obtain ⟨ne,hH⟩ := mem_erase.mp er
    rcases mem_insert.mp zxy with rfl | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
    · obtain rfl := mem_singleton.mp hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have xh : {x,y} ∈ incident H x := mem_filter.mpr ⟨line,by simp⟩
  have yh : {x,y} ∈ incident H y := mem_filter.mpr ⟨line,by simp⟩
  rw [card_erase_of_mem xh,card_erase_of_mem yh] at h
  have xd : 0 < deg H x := card_pos.mpr ⟨_,xh⟩
  have yd : 0 < deg H y := card_pos.mpr ⟨_,yh⟩
  change _ ≤ deg H x - 1 + (deg H y - 1) at h
  omega

theorem to_completion {Q : Family} (co : EFLCritical.Colorable Q 13) :
    EFL13Completion.Colorable Q := by
  obtain ⟨c,bd,proper⟩ := co
  refine ⟨fun L => ⟨c L.val,bd _ L.property⟩,?_⟩
  rintro L M ne ⟨x,hxL,hxM⟩ eq
  exact proper L.val L.property M.val M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨hxL,hxM⟩⟩ (congrArg Fin.val eq)

/-- Lift a coloring of the non-pair lines when at most five pairs occur. -/
theorem lift_over_five_pairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (p5 : count Q 2 ≤ 5) (col : EFLCritical.Colorable (Q.filter (3 ≤ ·.card)) 13) :
    EFL13Completion.Colorable Q := by
  apply to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  by_cases pop : (pairs H).Nonempty
  · have below : (pairs H).card ≤ 5 := (card_le_card (filter_subset_filter _ sub)).trans p5
    obtain ⟨x,y,ne,hl,d⟩ := light_pair (G := pairs H) (fun _ hm => (mem_filter.mp hm).2) below pop
    have hm := (mem_filter.mp hl).1
    have cx := degrees_in_subfamily g sub x
    have cy := degrees_in_subfamily g sub y
    have bound := neighbors_pair (H := H) hm
    have gt := crit _ hm
    omega
  apply badH (EFLCritical.restrict _ col)
  intro L lH
  have lQ := sub lH
  have size := g.size L lQ
  have noPair : L.card ≠ 2 := fun eq => pop ⟨L,mem_filter.mpr ⟨lH,eq⟩⟩
  exact mem_filter.mpr ⟨lQ,by omega⟩

/-- In an exact thirteen-point space the remaining triples use eleven colors
after the pairs are peeled. The at most two long lines get one color each. -/
theorem color_small_pair_and_long (Q : Family) (g : EFLLeeg15.Lineair Q)
    (p5 : count Q 2 ≤ 5) (t21 : count Q 3 ≤ 21) (a2 : (Q.filter (4 ≤ ·.card)).card ≤ 2) :
    EFL13Completion.Colorable Q := by
  apply lift_over_five_pairs Q g p5
  let T := Q.filter (·.card = 3)
  let A := Q.filter (4 ≤ ·.card)
  have hT : EFLCritical.Colorable T 11 :=
    triples_colorable_eleven T (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne)
      (fun _ l => (mem_filter.mp l).2) t21
  have hA : EFLCritical.Colorable A 2 := EFL13Pencils.own a2
  apply EFLCritical.restrict _ (EFL13Pencils.join hT hA)
  intro L l
  obtain ⟨lQ,large⟩ := mem_filter.mp l
  by_cases l3 : L.card = 3
  · exact mem_union_left _ (mem_filter.mpr ⟨lQ,l3⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨lQ,by omega⟩)

/-- The profile p5, t19, q1, f1 has a proper thirteen-coloring. -/
theorem m26_p5_t19_q1_f1_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p5 : count Q 2 = 5) (t19 : count Q 3 = 19)
    (q1 : count Q 4 = 1) (f1 : count Q 5 = 1) : EFL13Completion.Colorable Q := by
  apply color_small_pair_and_long Q ⟨size,lin,cover⟩ (by omega) (by omega)
  have sub : Q.filter (4 ≤ ·.card) ⊆ Q.filter (·.card = 4) ∪ Q.filter (·.card = 5) := by
    intro L l
    obtain ⟨hl,lower⟩ := mem_filter.mp l
    have upper := cap L hl
    by_cases e : L.card = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,by omega⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ count Q 4 + count Q 5 at b
  omega

end EFLM26OneQuad
