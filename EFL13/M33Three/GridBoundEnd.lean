module
public import EFL13.M33Three.GridBoundHubs
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q K S : Family} {h k x y : Fin 13} {A B C D E L : Line} {c : Line → Fin 6}
theorem shortage_le (crit : Critical S) (b : Block S K) (five : K.card = 5)
    (size : (S \ K).card ≤ 8) (ok : Paint (S \ K) c)
    {B E : Line} (a : A ∈ K) (d : B ∈ K) (e : E ∈ K)
    (ab : Disjoint (extNbr S K A) (extNbr S K B))
    (ae : Disjoint (extNbr S K A) (extNbr S K E))
    (be : Disjoint (extNbr S K B) (extNbr S K E)) : False := by
  let U := extNbr S K A ∪ extNbr S K B ∪ extNbr S K E
  have sz : U.card = 6 := by
    rw [show U = _ from rfl,card_union_of_disjoint (disjoint_union_left.mpr ⟨ae,be⟩),card_union_of_disjoint ab,
      b.count five a,b.count five d,b.count five e]
  have sub : U ⊆ S \ K := union_subset
    (union_subset (fun _ h => (b.remaining a h).1) (fun _ h => (b.remaining d h).1))
    (fun _ h => (b.remaining e h).1)
  have cols : U.image c ⊆ (extNbr S K A).image c := by
    intro z hz
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with u|u
      · exact mem_image_of_mem _ u
      exact crit.palette b ok d a u
    exact crit.palette b ok e a h
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (extNbr S K A).card by rw [b.count five a]; decide)
  have fix := crit.fix b a d hx (disjoint_left.mp ab hx)
  have full := fix.all ok (b.remaining a hx).1
  have le := (card_le_card cols).trans card_image_le
  rw [b.count five a] at le
  have up := card_union_le (((S \ K) \ U).image c) (U.image c)
  rw [← image_union,sdiff_union_of_subset sub,full] at up
  have bd := card_image_le (s:=(S \ K) \ U) (f:=c)
  rw [card_sdiff_of_subset sub,sz] at bd
  omega
theorem Hubs.tooSmall (u : Hubs Q K A B E h k) (lin : Linear Q)
    (t : count Q 3 ≤ 13) (crit : Critical (tri Q)) : False := by
  let R := tri Q \ K
  let X := extNbr (tri Q) K A
  let Y := extNbr (tri Q) K B
  let Z := extNbr (tri Q) K E
  obtain ⟨col,w⟩ := crit.2 A (u.block.low A u.a).1
  have ok : Paint R col := paint_sub (fun L hl => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hl).2 (e.symm ▸ u.a),(mem_sdiff.mp hl).1⟩) w
  have hx (T) (xt : T ∈ X) : h ∈ T :=
    (mem_filter.mp (show T ∈ R.filter (h ∈ ·) by rw [← show tri Q \ K = R from rfl,← u.u]; exact xt)).2
  have ky (T) (yt : T ∈ Y) : k ∈ T :=
    (mem_filter.mp (show T ∈ R.filter (k ∈ ·) by rw [← show tri Q \ K = R from rfl,← u.v]; exact yt)).2
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro W xw yw
    have rw' := (u.block.remaining u.a xw).1
    have hw := hx _ xw
    have kw := ky _ yw
    obtain ⟨T,xt,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({W} : Family).card < X.card by rw [card_singleton,show X.card = 2 from u.block.count u.five u.a]; decide)
    have tw : T ≠ W := fun e => ne (mem_singleton.mpr e)
    have rt := (u.block.remaining u.a xt).1
    have ht := hx _ xt
    have miss : T ∉ Y := fun yt => u.hk (lone_inter lin (mem_sdiff.mp rt).1 (mem_sdiff.mp rw').1
      tw (ky _ yt) kw ht hw)
    have rigid := crit.fix u.block u.a u.b xt miss
    have up := u.cap T rt
    rw [ite_eq_left ht] at up
    have bound := rigid.neighbour ok rt (by omega) (arm_adj rw' tw ht hw)
    have impossible := u.cap W rw'
    rw [ite_eq_left hw,ite_eq_left kw] at impossible
    omega
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr ?_
    intro W xw zw
    have rw' := (u.block.remaining u.a xw).1
    have rigid := crit.fix u.block u.a u.b xw (disjoint_left.mp dis xw)
    have bound := (rigid.many ok).trans card_image_le
    have up := u.cap W rw'
    rw [ite_eq_left (hx W xw),ite_eq_left zw] at up
    omega
  have yz : Disjoint Y Z := by
    refine disjoint_left.mpr ?_
    intro W yw zw
    have rw' := (u.block.remaining u.b yw).1
    have rigid := crit.fix u.block u.b u.a yw (disjoint_left.mp dis.symm yw)
    have bound := (rigid.many ok).trans card_image_le
    have up := u.cap W rw'
    rw [ite_eq_left (ky W yw),ite_eq_left zw] at up
    omega
  have sz : R.card ≤ 8 := by
    change (tri Q).card ≤ 13 at t
    have sub : K ⊆ tri Q := fun T ht => (u.block.low T ht).1
    rw [show R = tri Q \ K from rfl,card_sdiff_of_subset sub,u.five]
    omega
  exact shortage_le crit u.block u.five sz ok u.a u.b u.e dis xz yz

theorem noGrid (lin : Linear Q) (bound : count Q 3 ≤ 13) (cap : ∀ p, degree Q p ≤ 4)
    (crit : Critical (tri Q)) (xy : x ≠ y) (dx : degree Q x = 2) (dy : degree Q y = 2)
    (hk : h ≠ k) (dh : degree Q h = 4) (dk : degree Q k = 4)
    (high : ∀ p, degree Q p = 4 ↔ p = h ∨ p = k) : False := by
  obtain ⟨A,B,a,b,xa,xb,ha,kb,ak,bh,pa,pb⟩ := armsBound lin cap crit dx hk dh dk high
  obtain ⟨C,D,c,d,yc,yd,hc,kd,ck,dd,pc,pd⟩ := armsBound lin cap crit dy hk dh dk high
  have grid : Grid Q A B C D h k x y := ⟨a,b,c,d,dx,dy,dh,dk,high,xa,xb,yc,yd,ha,hc,kb,kd,ak,bh,ck,dd,
    fun j => by have := pa y j xy.symm; omega,fun j => by have := pb y j xy.symm; omega,
    fun j => by have := pc x j xy; omega,fun j => by have := pd x j xy; omega⟩

  obtain ⟨K,E,w⟩ := grid.hubsBound lin cap crit
  exact w.tooSmall lin bound crit

end EFL13M33Three.Outside.Regular
