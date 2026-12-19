module
public import EFL13.M34Low.Transport5
public import EFL13.M34Low.Core
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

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

theorem m34_p12_t22_q0_f0_five_hubs_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0)
    (max4 : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x ≤ 4)
    (b5 : (hubs (Q.filter (·.card = 2))).card = 5) : EFL13Completion.Colorable Q := by
  classical
  have g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have rk (L : Line) (l : L ∈ Q) : L.card ≤ 3 := by
    have top := cap L l
    have absent (k : ℕ) (empty : count Q k = 0) : L.card ≠ k := by
      intro e
      have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,e⟩⟩
      omega
    have h4 := absent 4 q0
    have h5 := absent 5 f0
    omega
  let P := pairs Q
  let T := triples Q
  have local_eq (x : Fin 13) : deg P x + 2 * deg T x = 12 := local_sum g rk x
  have even (x : Fin 13) : deg P x % 2 = 0 := by have := local_eq x; omega
  have gp : PairGraph P := fun _ h => (mem_filter.mp h).2
  obtain ⟨A,R,S,aP,rP,sP,rs,relevant,meet,limits,shape⟩ := five_hubs_transport gp p12 max4 even b5
  have col := color_reserved_core Q g rk t22.le A R S aP rP sP rs limits meet shape
  apply EFLM26OneQuad.to_completion
  by_contra bad
  obtain ⟨H,sub,badH,_,high⟩ := EFLCritical.critical_core Q bad
  let J := pairs H
  have jP : J ⊆ P := filter_subset_filter _ sub
  have jdeg (x : Fin 13) : deg J x ≤ deg P x := card_le_card (filter_subset_filter _ jP)
  have cut (x : Fin 13) : deg H x ≤ deg J x + deg T x := by
    have inc : incident H x ⊆ incident J x ∪ incident T x := by
      intro L l
      obtain ⟨lh,xl⟩ := mem_filter.mp l
      have lq := sub lh
      have lo := size L lq
      have hi := rk L lq
      by_cases isPair : L.card = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨lh,isPair⟩,xl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨lq,by omega⟩,xl⟩)
    exact (card_le_card inc).trans (card_union_le _ _)
  have no22 {x y : Fin 13} (lx : deg P x = 2) (ly : deg P y = 2) :
      ({x,y} : Line) ∉ H := by
    intro l
    have h := high _ l
    have n := neighbors_pair (H := H) l
    have cx := cut x
    have cy := cut y
    have dx := jdeg x
    have dy := jdeg y
    have tx := local_eq x
    have ty := local_eq y
    omega
  have forced {x y : Fin 13} (lx : deg P x = 2) (l : ({x,y} : Line) ∈ J) : deg J x = 2 := by
    have lh := (mem_filter.mp l).1
    have h := high _ lh
    have n := neighbors_pair (H := H) lh
    have cx := cut x
    have cy := cut y
    have dx := jdeg x
    have dy := jdeg y
    have tx := local_eq x
    have ty := local_eq y
    have my : deg P y ≤ 4 := max4 y
    omega
  have allJ : J ⊆ A := by
    rcases relevant with eq | ⟨eq,a,b,ab,ad,bd,edge,all⟩
    · exact eq.symm ▸ jP
    have cutA (z : Fin 13) (zd : deg P z = 2) : deg J z < 2 := by
      have edgeMiss : ({a,b} : Line) ∉ J := fun h => no22 ad bd (mem_filter.mp h).1
      have edgeZ : z ∈ ({a,b} : Line) := by rcases all z zd with rfl | rfl <;> simp
      have inc : incident J z ⊆ (incident P z).erase {a,b} := by
        intro L l
        obtain ⟨lj,zl⟩ := mem_filter.mp l
        exact mem_erase.mpr ⟨fun h => edgeMiss (h ▸ lj),mem_filter.mpr ⟨jP lj,zl⟩⟩
      have cap := card_le_card inc
      have edgeMem : ({a,b} : Line) ∈ incident P z := mem_filter.mpr ⟨edge,edgeZ⟩
      rw [card_erase_of_mem edgeMem] at cap
      change deg J z ≤ deg P z - 1 at cap
      omega
    intro L l
    rw [eq]
    refine mem_filter.mpr ⟨jP l,?_⟩
    intro z zl
    by_contra out
    have d4 : deg P z ≠ 4 := fun e => out (mem_hubs.mpr e)
    have m : deg P z ≤ 4 := max4 z
    have par := even z
    have pos : 0 < deg P z := card_pos.mpr ⟨L,mem_filter.mpr ⟨jP l,zl⟩⟩
    have zd : deg P z = 2 := by omega
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L (jP l))
    have less := cutA z zd
    rcases mem_insert.mp zl with rfl | za
    · have := forced zd l
      omega
    · obtain rfl := mem_singleton.mp za
      have := forced zd (by rwa [pair_comm])
      omega
  apply badH (EFLCritical.restrict _ col)
  intro L l
  have lq := sub l
  have mn := size L lq
  have mx := rk L lq
  by_cases pair : L.card = 2
  · exact mem_union_left _ (allJ (mem_filter.mpr ⟨l,pair⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨lq,by omega⟩)

end EFLM34Low
