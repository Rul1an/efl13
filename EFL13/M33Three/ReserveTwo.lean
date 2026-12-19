module
public import EFL13.M33Three.ReserveOption
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {N : Line} {a h u v w : Fin 13}

set_option maxHeartbeats 1300000 in
theorem orient (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (b : Balanced Q)
    (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (lows : low Q 2 = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (n : N ∈ tri Q) (xn : x ∈ N) (zn : z ∈ N)
    (ht : T ∈ tri Q) (clean : Clean Q T) (ok : Six ((tri Q).erase T))
    (shape : T = {u,v,h}) (dh : 4 ≤ degree Q h) (ut : u ∈ T) (vt : v ∈ T)
    (du : degree Q u = 3) (dv : degree Q v = 3) (uv : u ≠ v)
    (pu : ({x,u} : Line) ∈ pairs Q) (py : ({y,z} : Line) ∈ pairs Q)
    (pv : ({y,v} : Line) ∈ pairs Q) : Colorable Q := by
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Line).card < (helpers Q z).card by
      rw [card_pair uv]
      exact lt_of_lt_of_le (by decide : 2 < 4) (helpers_four lin b dz dx xz.symm n zn xn))
  obtain ⟨dw,_,pw⟩ := give lin cov cap n zn hw
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v,w} : Line).card < (helpers Q x).card by
      have := helpers_four lin b dx dz xz n xn zn
      have := card_insert_le u ({v,w} : Line)
      have := card_insert_le v ({w} : Line)
      rw [card_singleton] at this
      omega)
  simp only [mem_insert,mem_singleton,not_or] at na nw
  obtain ⟨da,_,pa⟩ := give lin cov cap n xn ha
  let R := (tri Q).erase T
  have bound (p) : (atPt R p).card ≤ degree Q p :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have col : Six (fork R a x u w z y v) := by
    apply fork_paint ok ((bound _).trans da.le) ((bound _).trans dw.le)
      ((bound _).trans dy.le) ((bound _).trans dz.le) ((bound _).trans dx.le) (before ht ut du) (before ht vt dv)
    all_goals grind
  apply enough_saved lin b sz cap clean col
  · exact fun _ c => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_insert_of_mem c))))
  · intro p hp
    rw [lows,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact two_saved p a u (by grind) na.1 pa pu (by simp [fork,pair_comm]) (by simp [fork])
    · exact two_saved p z v yz (by grind) py pv (by simp [fork,pair_comm]) (by simp [fork])
    · exact two_saved p w y (by grind) (by grind) pw (by rwa [pair_comm])
        (by simp [fork,pair_comm]) (by simp [fork])
  intro p hp
  obtain ⟨pt,dp⟩ := mem_filter.mp hp
  rw [shape,mem_insert,mem_insert,mem_singleton] at pt
  rcases pt with rfl|rfl|rfl
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pu,by simp [fork]⟩,by simp⟩⟩
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pv,by simp [fork]⟩,by simp⟩⟩
  · omega
end EFL13M33Three.Outside.Regular.Reserve
