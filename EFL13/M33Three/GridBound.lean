module
public import EFL13.M33Three.CoreClosed
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q K S : Family} {h k x y : Fin 13} {A B C D E L : Line} {c : Line → Fin 6}
set_option maxHeartbeats 450000 in
theorem armsBound (lin : Linear Q) (cap : ∀ p, degree Q p ≤ 4) (crit : Critical (tri Q))
    (dx : degree Q x = 2) (hk : h ≠ k) (dh : degree Q h = 4) (dk : degree Q k = 4)
    (high : ∀ p, degree Q p = 4 ↔ p = h ∨ p = k) :
    ∃ A B, LowLine (tri Q) A ∧ LowLine (tri Q) B ∧ x ∈ A ∧ x ∈ B ∧ h ∈ A ∧ k ∈ B ∧
      k ∉ A ∧ h ∉ B ∧ (∀ p ∈ A, p ≠ x → 3 ≤ degree Q p) ∧
      (∀ p ∈ B, p ≠ x → 3 ≤ degree Q p) := by
  obtain ⟨T,U,ne,eq⟩ := card_eq_two.mp (show ((tri Q).filter (x ∈ ·)).card = 2 from dx)
  have st : T ∈ (tri Q).filter (x ∈ ·) := eq.symm ▸ mem_insert_self _ _
  have su : U ∈ (tri Q).filter (x ∈ ·) := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨tt,xt⟩ := mem_filter.mp st
  obtain ⟨tu,xu⟩ := mem_filter.mp su
  have hx : h ≠ x := fun e => by rw [e,dx] at dh; contradiction
  have kx : k ≠ x := fun e => by rw [e,dx] at dk; contradiction
  have score (L) (tl : L ∈ tri Q) (xl : x ∈ L) :
      (touch (tri Q) L).card + 3 = 2 + ∑ p ∈ L.erase x, degree Q p := by
    have e := touch_score lin (Subset.rfl : tri Q ⊆ tri Q) tl
    have idg (p) : degree (tri Q) p = degree Q p := by
      unfold degree
      rw [tri_sub (Subset.rfl : tri Q ⊆ tri Q)]
    simp_rw [idg] at e
    rwa [← add_sum_erase _ _ xl,dx] at e
  have need (L) (tl : L ∈ tri Q) (xl : x ∈ L) : h ∈ L ∨ k ∈ L := by
    by_contra! no
    have up := sum_le_sum (s:=L.erase x) (fun p hp => show degree Q p ≤ 3 from by
      have neq : degree Q p ≠ 4 := fun e => by
        rcases (high p).mp e with rfl|rfl
        · exact no.1 (mem_erase.mp hp).2
        · exact no.2 (mem_erase.mp hp).2
      have := cap p
      omega)
    rw [sum_const,smul_eq_mul,card_erase_of_mem xl,(mem_filter.mp tl).2] at up
    have := score L tl xl
    have := crit.large L tl
    omega
  have a : ¬ (h ∈ T ∧ h ∈ U) := fun j => hx (lone_inter lin tt tu ne xt xu j.1 j.2)
  have b : ¬ (k ∈ T ∧ k ∈ U) := fun j => kx (lone_inter lin tt tu ne xt xu j.1 j.2)
  have exactly (L) (tl : L ∈ tri Q) (xl : x ∈ L) (one : ¬ (h ∈ L ∧ k ∈ L)) :
      LowLine (tri Q) L ∧ ∀ p ∈ L, p ≠ x → 3 ≤ degree Q p := by
    have e := score L tl xl
    have big := crit.large L tl
    have step (p) (hp : p ∈ L.erase x) :
        3 ≤ degree Q p ∧ (touch (tri Q) L).card = 6 := by
      obtain ⟨q,hq⟩ := card_eq_one.mp (show ((L.erase x).erase p).card = 1 by
        rw [card_erase_of_mem hp,card_erase_of_mem xl,(mem_filter.mp tl).2])
      have ql : q ∈ (L.erase x).erase p := hq.symm ▸ mem_singleton_self _
      obtain ⟨qp,ql⟩ := mem_erase.mp ql
      have different : ¬ (degree Q p = 4 ∧ degree Q q = 4) := by
        rw [high,high]
        have := (mem_erase.mp hp).2
        have := (mem_erase.mp ql).2
        grind
      have := cap p
      have := cap q
      rw [← add_sum_erase _ _ hp,hq,sum_singleton] at e
      omega
    obtain ⟨p,pl⟩ := card_pos.mp (show 0 < (L.erase x).card by rw [card_erase_of_mem xl,(mem_filter.mp tl).2]; decide)
    exact ⟨⟨tl,(step p pl).2⟩,fun r h n => (step r (mem_erase.mpr ⟨n,h⟩)).1⟩
  have th := need T tt xt
  have uh := need U tu xu
  obtain ⟨lt,at'⟩ := exactly T tt xt (fun z => uh.elim (fun u => a ⟨z.1,u⟩) (fun u => b ⟨z.2,u⟩))
  obtain ⟨lu,au⟩ := exactly U tu xu (fun z => th.elim (fun v => a ⟨v,z.1⟩) (fun v => b ⟨v,z.2⟩))
  rcases th with ht|kt
  · have u := uh.resolve_left (fun u => a ⟨ht,u⟩)
    exact ⟨T,U,lt,lu,xt,xu,ht,u,fun v => b ⟨v,u⟩,fun v => a ⟨ht,v⟩,at',au⟩
  have u := uh.resolve_right (fun v => b ⟨kt,v⟩)
  exact ⟨U,T,lu,lt,xu,xt,u,kt,fun v => b ⟨kt,v⟩,fun v => a ⟨v,u⟩,au,at'⟩
theorem Grid.fifthBound (g : Grid Q A B C D h k x y) (lin : Linear Q) (cap : ∀ p, degree Q p ≤ 4) (crit : Critical (tri Q)) :
    ∃ E, LowLine (tri Q) E ∧ h ∉ E ∧ k ∉ E ∧ E ∈ touch (tri Q) A ∧
      E ∈ touch (tri Q) B ∧ E ∈ touch (tri Q) C ∧ E ∈ touch (tri Q) D := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := g.ne
  obtain ⟨z,hz⟩ := (g.cross crit).1
  obtain ⟨za,zd⟩ := mem_inter.mp hz
  have zx : z ≠ x := fun e => g.xd (e ▸ zd)
  have zh : z ≠ h := fun e => g.dh' (e ▸ zd)
  have zk : z ≠ k := fun e => g.ak (e ▸ za)
  have dz : degree Q z = 3 := by
    have eq := touch_score lin (Subset.rfl : tri Q ⊆ tri Q) g.la.1
    have d (p) : degree (tri Q) p = degree Q p := by
      unfold degree
      rw [tri_sub (Subset.rfl : tri Q ⊆ tri Q)]
    simp_rw [d] at eq
    have hx : h ≠ x := fun e => by have := g.dh; rw [e,g.dx] at this; contradiction
    have ha := mem_erase.mpr ⟨hx,g.ha⟩
    have zz : z ∈ (A.erase x).erase h := mem_erase.mpr ⟨zh,mem_erase.mpr ⟨zx,za⟩⟩
    have singleton : (A.erase x).erase h = {z} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr zz)
      rw [card_erase_of_mem ha,card_erase_of_mem g.xa,(mem_filter.mp g.la.1).2,card_singleton]
    rw [g.la.2,← add_sum_erase _ _ g.xa,← add_sum_erase _ _ ha,singleton,sum_singleton,g.dx,g.dh] at eq
    omega
  obtain ⟨E,he,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({A,D} : Family).card < ((tri Q).filter (z ∈ ·)).card from
      show ({A,D} : Family).card < degree Q z by rw [dz]; have := card_insert_le A ({D} : Family); simp at this; omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨se,ze⟩ := mem_filter.mp he
  have nh : h ∉ E := fun hE => zh (lone_inter lin se g.la.1 out.1 hE g.ha ze za)
  have nk : k ∉ E := fun kE => zk (lone_inter lin se g.ld.1 out.2 kE g.kd ze zd)
  have deg : (touch (tri Q) E).card = 6 := by
    have up := sum_le_sum (s:=E) (fun p hp => show degree (tri Q) p ≤ 3 from by
      have no : degree Q p ≠ 4 := fun e => (g.high p|>.mp e).elim (fun j => nh (j ▸ hp)) (fun j => nk (j ▸ hp))
      have := cap p
      have := deg_mono (Subset.rfl : tri Q ⊆ tri Q) p
      omega)
    rw [sum_const,smul_eq_mul,(mem_filter.mp se).2] at up
    have := touch_score lin (Subset.rfl : tri Q ⊆ tri Q) se
    have := crit.large E se
    omega
  have eb : E ≠ B := fun e => nk (e.symm ▸ g.kb)
  have ec : E ≠ C := fun e => nh (e.symm ▸ g.hc)
  have ae := arm_adj se (Ne.symm out.1) za ze
  have de := arm_adj se (Ne.symm out.2) zd ze
  exact ⟨E,⟨se,deg⟩,nh,nk,ae,hit_from se eb
    (crit.square g.la.1 g.ld.1 ad eb ae (arm_adj g.lb.1 ab g.xa g.xb)
      de (arm_adj g.lb.1 bd.symm g.kd g.kb) deg.le g.la.2.le g.lb.2.le g.ld.2.le),
    hit_from se ec (crit.square g.la.1 g.ld.1 ad ec ae (arm_adj g.lc.1 ac g.ha g.hc)
      de (arm_adj g.lc.1 cd.symm g.yd g.yc) deg.le g.la.2.le g.lc.2.le g.ld.2.le),de⟩
end EFL13M33Three.Outside.Regular
