module
public import EFL13.M33Three.CoreHubs
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q K : Family} {h k : Fin 13} {A B E : Line}

theorem Hubs.impossible (u : Hubs Q K A B E h k) (lin : Linear Q)
    (t : count Q 3 = 13) (crit : Critical (tri Q)) : False := by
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
  have sz : R.card = 8 := by
    change (tri Q).card = 13 at t
    have sub : K ⊆ tri Q := fun T ht => (u.block.low T ht).1
    rw [show R = tri Q \ K from rfl,card_sdiff_of_subset sub,t,u.five]
  exact critical_shortage crit u.block u.five sz ok u.a u.b u.e dis xz yz

theorem colour122 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (hi : energy Q ≤ 122) : Colorable Q := by
  apply reduce_fano lin sz cov cap t
  intro needs
  have crit := critical_full lin t hi needs
  obtain ⟨A,B,C,D,h,k,x,y,g⟩ := grid_exists lin t needs.1.1 hi crit
  obtain ⟨K,E,u⟩ := g.hubs lin t hi crit
  exact (u.impossible lin t crit).elim

theorem reduce123 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : 123 ≤ energy Q → Pivot Q → Colorable Q) : Colorable Q := by
  by_cases hi : energy Q ≤ 122
  · exact colour122 lin sz cov cap t hi
  exact reduce_pivot lin sz cov cap t (fun _ => solve (by omega))

end EFL13M33Three.Outside.Regular
