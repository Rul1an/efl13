module
public import EFL13.M26One.Result
public import EFL13.ThreeFives25.Graph
public import EFL13.M20.Telling
public import EFL13.TriplePencils
public import EFL13.PairCompletion
@[expose] public section

namespace EFLM27Structural
open Finset EFL13Geometry EFLThreeFivesM25

def pairs (G : Family) : Family := G.filter (·.card = 2)

private theorem near {G : Family} {x y : Fin 13} :
    y ∈ around G x ↔ y ≠ x ∧ ({x,y} : Line) ∈ G := by simp [around]

private theorem incidence_sum {G : Family} (gp : PairGraph G) :
    (∑ x : Fin 13, deg G x) = 2 * G.card := by
  have e := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

private theorem near_symm {G : Family} {x y : Fin 13} (h : y ∈ around G x) :
    x ∈ around G y := by
  obtain ⟨ne,hp⟩ := near.mp h
  exact near.mpr ⟨ne.symm,by rwa [pair_comm]⟩

/-- Either a light edge exists or the six edges form a star. -/
theorem light_or_star {G : Family} (gp : PairGraph G) (small : G.card ≤ 6)
    (pop : G.Nonempty) :
    (∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ G ∧ deg G x / 2 + deg G y / 2 ≤ 2) ∨
    ∃ x : Fin 13, deg G x = 6 ∧ incident G x = G := by
  classical
  by_cases light : ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ G ∧ deg G x / 2 + deg G y / 2 ≤ 2
  · exact Or.inl light
  push Not at light
  apply Or.inr
  obtain ⟨x,_,largest⟩ := exists_max_image (univ : Line) (deg G) univ_nonempty
  have mx (y : Fin 13) : deg G y ≤ deg G x := largest y (mem_univ _)
  let N := around G x
  have cate : N.card = deg G x := card_around gp x
  have xnot : x ∉ N := by simp [N,around]
  have atLeast4 : 4 ≤ deg G x := by
    obtain ⟨L,hL⟩ := pop
    obtain ⟨a,b,eq,rfl⟩ := card_eq_two.mp (gp L hL)
    have h := light a b eq hL
    have ha := mx a
    have hb := mx b
    omega
  have ub : deg G x ≤ 6 := (card_le_card (filter_subset _ _)).trans small
  have six : deg G x = 6 := by
    by_contra! hne
    have lower (y : Fin 13) (hy : y ∈ N) : 2 ≤ deg G y := by
      obtain ⟨different,hp⟩ := near.mp hy
      have := light x y different.symm hp
      omega
    have sum := sum_le_sum_of_subset (subset_univ (insert x N)) (f := deg G)
    rw [sum_insert xnot,incidence_sum gp] at sum
    have lo := sum_le_sum lower
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,cate] at lo
    have four : deg G x = 4 := by omega
    have two_exact (y : Fin 13) (hy : y ∈ N) : deg G y = 2 := by
      have a : ∑ _z ∈ N.erase y, 2 ≤ ∑ z ∈ N.erase y, deg G z :=
        sum_le_sum (fun z hz => lower z (mem_of_mem_erase hz))
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hy,cate,four] at a
      have ex := sum_erase_add N (deg G) hy
      have := lower y hy
      omega
    have zero_outside (z : Fin 13) (hzx : z ≠ x) (hzn : z ∉ N) : deg G z = 0 := by
      have zn : z ∉ insert x N := by simp [hzx,hzn]
      have b := sum_le_sum_of_subset (subset_univ (insert z (insert x N))) (f := deg G)
      rw [sum_insert zn,sum_insert xnot,incidence_sum gp] at b
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < N.card)
    have dy := two_exact y hy
    have xy : x ∈ around G y := near_symm hy
    have cd := card_around gp y
    have rest : ((around G y).erase x).card = 1 := by rw [card_erase_of_mem xy,cd,dy]
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((around G y).erase x).card)
    obtain ⟨zx,hz'⟩ := mem_erase.mp hz
    obtain ⟨zy,l⟩ := near.mp hz'
    have zp : 0 < deg G z := by
      rw [← card_around gp z]
      exact card_pos.mpr ⟨y,near_symm hz'⟩
    have zn : z ∈ N := by
      by_contra h
      have := zero_outside z zx h
      omega
    have dz := two_exact z zn
    have := light y z zy.symm l
    omega
  refine ⟨x,six,eq_of_subset_of_card_le (filter_subset _ _) ?_⟩
  change G.card ≤ deg G x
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

/-- The non-pair coloring extends unless the pairs form exactly a six-edge star. -/
theorem lift_over_six_pairs_or_star (Q : Family) (g : EFLLeeg15.Lineair Q)
    (p6 : count Q 2 ≤ 6) (col : EFLCritical.Colorable (Q.filter (3 ≤ ·.card)) 13) :
    EFL13Completion.Colorable Q ∨ ∃ x : Fin 13, deg (pairs Q) x = 6 ∧ incident (pairs Q) x = pairs Q := by
  by_cases star : ∃ x : Fin 13, deg (pairs Q) x = 6 ∧ incident (pairs Q) x = pairs Q
  · exact Or.inr star
  apply Or.inl
  apply EFLM26OneQuad.to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  have psub : pairs H ⊆ pairs Q := filter_subset_filter _ sub
  by_cases pop : (pairs H).Nonempty
  · have below : (pairs H).card ≤ 6 := (card_le_card psub).trans p6
    rcases light_or_star (G := pairs H) (fun _ hm => (mem_filter.mp hm).2) below pop with light | big
    · obtain ⟨x,y,ne,hl,d⟩ := light
      have hm := (mem_filter.mp hl).1
      have cx := degrees_in_subfamily g sub x
      have cy := degrees_in_subfamily g sub y
      have bound := neighbors_pair (H := H) hm
      have gt := crit _ hm
      omega
    · obtain ⟨x,xd,_⟩ := big
      have mono : deg (pairs H) x ≤ deg (pairs Q) x := card_le_card (filter_subset_filter _ psub)
      have cap : deg (pairs Q) x ≤ 6 := (card_le_card (filter_subset _ _)).trans p6
      have eq : deg (pairs Q) x = 6 := by omega
      exact star ⟨x,eq,eq_of_subset_of_card_le (filter_subset _ _) (by
        change count Q 2 ≤ deg (pairs Q) x
        omega)⟩
  apply badH (EFLCritical.restrict _ col)
  intro L lH
  have lQ := sub lH
  have size := g.size L lQ
  have noPair : L.card ≠ 2 := fun eq => pop ⟨L,mem_filter.mpr ⟨lH,eq⟩⟩
  exact mem_filter.mpr ⟨lQ,by omega⟩

theorem lift_over_six_pairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (p6 : count Q 2 ≤ 6) (noStar : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x < 6)
    (col : EFLCritical.Colorable (Q.filter (3 ≤ ·.card)) 13) : EFL13Completion.Colorable Q := by
  rcases lift_over_six_pairs_or_star Q g p6 col with good | ⟨x,xd,_⟩
  · exact good
  · exact False.elim ((Nat.ne_of_lt (noStar x)) xd)

end EFLM27Structural
