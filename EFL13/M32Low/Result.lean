module
public import EFL13.M32Low.Lists
public import EFL13.M26One.M28
@[expose] public section

namespace EFLM32Low
open Finset EFL13Geometry EFLThreeFivesM25
open EFLM26OneQuad (all_triples_colorable to_completion)

private def pairs (Q : Family) : Family := Q.filter (·.card = 2)
private def triples (Q : Family) : Family := Q.filter (·.card = 3)

private theorem local_sum {Q : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (x : Fin 13) :
    deg (pairs Q) x + 2 * deg (triples Q) x = 12 := by
  have raw := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at raw
  have oneline (L : Line) (l : L ∈ incident Q x) :
      L.card - 1 = (if L.card = 2 then 1 else 0) + (if L.card = 3 then 2 else 0) := by
    have low := g.size L (mem_filter.mp l).1
    have hi := rk L (mem_filter.mp l).1
    by_cases h : L.card = 2
    · simp [h]
    · have h3 : L.card = 3 := by omega
      simp [h3]
  rw [sum_congr rfl oneline,sum_add_distrib,← sum_filter,← sum_filter] at raw
  have eq (k : ℕ) : (incident Q x).filter (·.card = k) = incident (Q.filter (·.card = k)) x := by
    simp [incident,filter_filter,and_comm]
  rw [eq,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.mul_comm] at raw
  exact raw

private theorem degrees_split_upper {Q H : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (sub : H ⊆ Q) (x : Fin 13) :
    deg H x ≤ deg (pairs Q) x + deg (triples Q) x := by
  have inc : incident H x ⊆ incident (pairs Q) x ∪ incident (triples Q) x := by
    intro L l
    obtain ⟨hl,xl⟩ := mem_filter.mp l
    have q := sub hl
    have lo := g.size L q
    have hi := rk L q
    by_cases h : L.card = 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨q,h⟩,xl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨q,by omega⟩,xl⟩)
  exact (card_le_card inc).trans (card_union_le _ _)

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

/-- Rank-three exact spaces with pair degree at most four and at most three degree-four points. -/
theorem color_with_at_most_three_hubs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3)
    (degree : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x ≤ 4)
    (fewHubs : (hubs (Q.filter (·.card = 2))).card ≤ 3) :
    EFL13Completion.Colorable Q := by
  classical
  let P := pairs Q
  let T := triples Q
  let B := hubs P
  have local_eq (x : Fin 13) : deg P x + 2 * deg T x = 12 := local_sum g rk x
  have lowerHub (x : Fin 13) (hx : x ∈ B) : deg T x = 4 := by
    have p4 := mem_hubs.mp hx
    have := local_eq x
    omega
  have notHub (x : Fin 13) (hx : x ∉ B) : deg P x ≤ 2 := by
    have p4 : deg P x ≠ 4 := fun h => hx (mem_hubs.mpr h)
    have cap : deg P x ≤ 4 := degree x
    have := local_eq x
    omega
  have b3 : B.card ≤ 3 := fewHubs
  obtain ⟨raw,bounded,triangle_proper⟩ := all_triples_colorable T
    (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne) (fun _ l => (mem_filter.mp l).2)
  let c (L : Line) : Fin 13 := if h : L ∈ T then ⟨raw L,bounded L h⟩ else 0
  have tc {L : Line} (l : L ∈ T) : (c L).val = raw L := by simp [c,l]
  have tripProper (L : Line) (l : L ∈ T) (M : Line) (m : M ∈ T)
      (ne : L ≠ M) (hit : (L ∩ M).Nonempty) : c L ≠ c M := by
    intro e
    have ev := congrArg Fin.val e
    rw [tc l,tc m] at ev
    exact triangle_proper L l M m ne hit ev
  apply to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  let G := pairs H
  have gp : PairGraph G := fun _ l => (mem_filter.mp l).2
  have gpSub : G ⊆ P := filter_subset_filter _ sub
  have mono_deg (x : Fin 13) : deg G x ≤ deg P x :=
    card_le_card (filter_subset_filter _ gpSub)
  have every (L : Line) (l : L ∈ G) : (L ∩ B).Nonempty := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    by_contra none
    have nx : x ∉ B := fun hx => none ⟨x,mem_inter.mpr ⟨by simp,hx⟩⟩
    have ny : y ∉ B := fun hy => none ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩
    have vx := notHub x nx
    have vy := notHub y ny
    have ex := local_eq x
    have ey := local_eq y
    have bx := degrees_split_upper g rk sub x
    have byy := degrees_split_upper g rk sub y
    change deg H x ≤ deg P x + deg T x at bx
    change deg H y ≤ deg P y + deg T y at byy
    have hm := (mem_filter.mp l).1
    have bd := neighbors_pair (H := H) hm
    have hi := crit _ hm
    omega
  let used (L : Line) := (L.biUnion (incident T)).image c
  let Λ (L : Line) : Finset (Fin 13) := univ \ used L
  have avail {x y : Fin 13} (ne : x ≠ y) :
      13 ≤ (Λ {x,y}).card + deg T x + deg T y := by
    have usedCap : (used {x,y}).card ≤ deg T x + deg T y := by
      have count := card_biUnion_le (s := ({x,y} : Line)) (t := incident T)
      rw [sum_insert (by simpa using ne),sum_singleton] at count
      exact card_image_le.trans count
    have gap := le_card_sdiff (used {x,y}) (univ : Finset (Fin 13))
    rw [card_univ,Fintype.card_fin] at gap
    change 13 - (used {x,y}).card ≤ (Λ {x,y}).card at gap
    omega
  have aList (L : Line) (l : L ∈ internal G B) : 3 ≤ (Λ L).card := by
    obtain ⟨Gmem,within⟩ := mem_filter.mp l
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L Gmem)
    have hx := lowerHub x (within (by simp))
    have hy := lowerHub y (within (by simp))
    have a := avail ne
    omega
  have cList (x y : Fin 13) (hx : x ∈ B) (hy : y ∉ B) (hg : ({x,y} : Line) ∈ G) :
      4 ≤ (Λ {x,y}).card := by
    have ne : x ≠ y := fun eq => hy (eq ▸ hx)
    have a := avail ne
    have tx := lowerHub x hx
    have ty := local_eq y
    have positive : 0 < deg P y := by
      exact card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨gpSub hg,by simp⟩⟩
    omega
  obtain ⟨d,allowed,proper⟩ := color_pairs_from_lists gp B b3 every
    (fun x _ => (mono_deg x).trans (degree x)) (fun y hy => (mono_deg y).trans (notHub y hy)) Λ aList cList
  have crossProper (L M : Line) (l : L ∈ G) (m : M ∈ T) (hit : (L ∩ M).Nonempty) :
      d L ≠ c M := by
    intro e
    have ban := (mem_sdiff.mp (allowed L l)).2
    obtain ⟨x,hx⟩ := hit
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    exact ban (mem_image.mpr ⟨M,mem_biUnion.mpr ⟨x,xl,mem_filter.mpr ⟨m,xm⟩⟩,e.symm⟩)
  have rest (L : Line) (hl : L ∈ H) (notPair : L ∉ G) : L ∈ T := by
    have l := sub hl
    have low := g.size L l
    have hi := rk L l
    have ne : L.card ≠ 2 := fun eq => notPair (mem_filter.mpr ⟨hl,eq⟩)
    exact mem_filter.mpr ⟨l,by omega⟩
  let col (L : Line) : Fin 13 := if L ∈ G then d L else c L
  apply badH
  refine ⟨fun L => (col L).val,fun L _ => (col L).isLt,?_⟩
  intro L l M m ne touch equal
  have ev : col L = col M := Fin.ext equal
  by_cases lp : L ∈ G <;> by_cases mp : M ∈ G
  · exact proper L lp M mp ne touch (by simpa [col,lp,mp] using ev)
  · exact crossProper L M lp (rest M m mp) touch (by simpa [col,lp,mp] using ev)
  · exact crossProper M L mp (rest L l lp) (by simpa [inter_comm] using touch)
      (by simpa [col,lp,mp] using ev.symm)
  · exact tripProper L (rest L l lp) M (rest M m mp) ne touch (by simpa [col,lp,mp] using ev)

/-- The nine-pair condition supplies the hub bound automatically. -/
theorem color_low_pair_degree (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (p9 : count Q 2 ≤ 9)
    (degree : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x ≤ 4) :
    EFL13Completion.Colorable Q :=
  color_with_at_most_three_hubs Q g rk degree
    (hub_bound (P := pairs Q) (fun _ h => (mem_filter.mp h).2) p9)

theorem m32_p9_t23_q0_f0_low_pair_degree_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p9 : count Q 2 = 9) (_t23 : count Q 3 = 23)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0)
    (degree : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x ≤ 4) : EFL13Completion.Colorable Q := by
  apply color_low_pair_degree Q ⟨size,lin,cover⟩ ?_ p9.le degree
  intro L l
  have top := cap L l
  have missing (k : ℕ) (empty : count Q k = 0) : L.card ≠ k := by
    intro e
    have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,e⟩⟩
    omega
  have h4 := missing 4 q0
  have h5 := missing 5 f0
  omega

end EFLM32Low
