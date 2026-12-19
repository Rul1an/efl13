module
public import EFL13.M33Three.CoreArms
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h k x y : Fin 13} {A B C D E : Line}

structure Grid (Q : Family) (A B C D : Line) (h k x y : Fin 13) : Prop where
  la : LowLine (tri Q) A
  lb : LowLine (tri Q) B
  lc : LowLine (tri Q) C
  ld : LowLine (tri Q) D
  dx : degree Q x = 2
  dy : degree Q y = 2
  dh : degree Q h = 4
  dk : degree Q k = 4
  high : ∀ p, degree Q p = 4 ↔ p = h ∨ p = k
  xa : x ∈ A
  xb : x ∈ B
  yc : y ∈ C
  yd : y ∈ D
  ha : h ∈ A
  hc : h ∈ C
  kb : k ∈ B
  kd : k ∈ D
  ak : k ∉ A
  bh : h ∉ B
  ck : k ∉ C
  dh' : h ∉ D
  ya : y ∉ A
  yb : y ∉ B
  xc : x ∉ C
  xd : x ∉ D

theorem grid_exists (lin : Linear Q) (t : count Q 3 = 13) (lo : 121 ≤ energy Q)
    (hi : energy Q ≤ 122) (crit : Critical (tri Q)) : ∃ A B C D h k x y, Grid Q A B C D h k x y := by
  obtain ⟨x,y,h,k,xy,hk,dx,dy,dh,dk,high,_⟩ := exact_degrees lin t lo hi
  obtain ⟨A,B,a,b,xa,xb,ha,kb,ak,bh,pa,pb⟩ := arms lin t hi crit dx hk dh dk high
  obtain ⟨C,D,c,d,yc,yd,hc,kd,ck,dd,pc,pd⟩ := arms lin t hi crit dy hk dh dk high
  exact ⟨A,B,C,D,h,k,x,y,a,b,c,d,dx,dy,dh,dk,high,xa,xb,yc,yd,ha,hc,kb,kd,ak,bh,ck,dd,
    fun j => by have := pa y j xy.symm; omega,fun j => by have := pb y j xy.symm; omega,
    fun j => by have := pc x j xy; omega,fun j => by have := pd x j xy; omega⟩

theorem Grid.ne (g : Grid Q A B C D h k x y) :
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D :=
  ⟨fun e => g.bh (e ▸ g.ha),fun e => g.xc (e ▸ g.xa),fun e => g.xd (e ▸ g.xa),
    fun e => g.xc (e ▸ g.xb),fun e => g.xd (e ▸ g.xb),fun e => g.dh' (e ▸ g.hc)⟩

theorem Grid.cross (g : Grid Q A B C D h k x y) (crit : Critical (tri Q)) :
    (A ∩ D).Nonempty ∧ (B ∩ C).Nonempty := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := g.ne
  have ba := arm_adj g.la.1 ab.symm g.xb g.xa
  have ca := arm_adj g.la.1 ac.symm g.hc g.ha
  have bd' := arm_adj g.ld.1 bd g.kb g.kd
  have cd' := arm_adj g.ld.1 cd g.yc g.yd
  exact ⟨crit.square g.lb.1 g.lc.1 bc ad ba bd' ca cd' g.la.2.le g.lb.2.le g.ld.2.le g.lc.2.le,
    crit.square g.la.1 g.ld.1 ad bc (adjacent_sym g.lb.1 ba) (adjacent_sym g.lc.1 ca)
      (adjacent_sym g.lb.1 bd') (adjacent_sym g.lc.1 cd') g.lb.2.le g.la.2.le g.lc.2.le g.ld.2.le⟩

theorem hit_from (st : T ∈ S) (ne : T ≠ L) (hit : (T ∩ L).Nonempty) : T ∈ touch S L :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨ne,st⟩,by rwa [inter_comm]⟩

theorem Grid.fifth (g : Grid Q A B C D h k x y) (lin : Linear Q) (t : count Q 3 = 13)
    (hi : energy Q ≤ 122) (crit : Critical (tri Q)) :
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
      have := (tight_range lin t hi p).2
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
