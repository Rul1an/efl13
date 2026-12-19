module
public import EFL13.M33Three.ReservePath
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {a h u v w : Fin 13}

theorem enough_saved (lin : Linear Q) (b : Balanced Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (clean : Clean Q T) (ok : Six A)
    (sub : (tri Q).erase T ⊆ A)
    (two : ∀ p ∈ low Q 2, 2 ≤ (atPt (pairs Q ∩ A) p).card)
    (one : ∀ p ∈ Demand Q T, (atPt (pairs Q ∩ A) p).Nonempty) : Colorable Q := by
  apply finish sz cap ok sub
  · intro p
    have := b.lower p
    have bd := save (A:=A) lin b p
    by_cases ep : degree Q p = 2
    · have h := two _ (mem_filter.mpr ⟨mem_univ _,ep⟩)
      omega
    omega
  intro p pt
  have l := clean p pt
  have bd := save (A:=A) lin b p
  by_cases ep : degree Q p = 3
  · have ho := card_pos.mpr (one p (mem_filter.mpr ⟨pt,ep⟩))
    omega
  omega

theorem before (ht : T ∈ tri Q) (xt : x ∈ T) (d : degree Q x = 3) :
    (atPt ((tri Q).erase T) x).card ≤ 2 := by
  have eq : atPt ((tri Q).erase T) x = (atPt (tri Q) x).erase T := by ext; simp [atPt]; tauto
  rw [eq,card_erase_of_mem (show T ∈ atPt (tri Q) x from mem_filter.mpr ⟨ht,xt⟩)]
  change degree Q x - 1 ≤ 2
  omega

set_option maxHeartbeats 1300000 in
theorem colour_one (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (r : Plane.Remaining Q)
    (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (lows : low Q 2 = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (m : L ∈ tri Q) (xl : x ∈ L) (yl : y ∈ L)
    (px : ({x,z} : Line) ∈ pairs Q) (py : ({y,z} : Line) ∈ pairs Q) : Colorable Q := by
  obtain ⟨b,_,absent,S,sub,crit,_,_,same⟩ := r
  obtain ⟨T,ht,h,hh,th,alone,clean,u,ut,hu⟩ :=
    find lin b sub crit same dx dy dz lows xy m xl yl
  have dh := (mem_filter.mp hh).2
  have du := (mem_filter.mp (mem_sdiff.mp hu).1).2
  have uh : u ≠ h := by grind
  have szT := (mem_filter.mp ht).2
  obtain ⟨v,vt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,h} : Line).card < T.card by rw [card_pair uh,szT]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have dv : degree Q v = 3 := le_antisymm (by
    by_contra! ge
    exact out.2 (alone.2.2 _ vt (mem_filter.mpr ⟨mem_univ _,ge⟩))) (clean v vt)
  have shape : T = {u,v,h} := by
    refine (eq_of_subset_of_card_le (insert_subset ut (insert_subset vt (singleton_subset_iff.mpr th))) ?_).symm
    rw [card_insert_of_notMem (by simp [Ne.symm out.1,uh]),card_pair out.2,szT]
  obtain ⟨w,hw⟩ := (enough lin b ht vt dv hh th).1
  obtain ⟨dw,nw,pw⟩ := give lin cov cap ht vt hw
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v,w} : Line).card < (helpers Q y).card by
      have := helpers_four lin b dy dx xy.symm m yl xl
      have := card_insert_le u ({v,w} : Line)
      have := card_insert_le v ({w} : Line)
      rw [card_singleton] at this
      omega)
  simp only [mem_insert,mem_singleton,not_or] at na
  have da := (mem_filter.mp (mem_sdiff.mp ha).1).2
  have pair (p q) (dp : degree Q p = 2) (hq : q ∈ helpers Q p) : ({p,q} : Line) ∈ pairs Q := by
    obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card from
      show 0 < degree Q p by omega)
    exact (give lin cov cap (mem_filter.mp hb).1 (mem_filter.mp hb).2 hq).2.2
  have pa := pair y a dy ha
  have pu := pair x u dx hu
  let R := (tri Q).erase T
  have bound (p) : (atPt R p).card ≤ degree Q p :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have ok := Plane.remove lin t b absent ht h hh th
  have col : Six (chain R a y z x u v w) := by
    apply path ok ((bound _).trans da.le) ((bound _).trans dw.le)
      ((bound _).trans dy.le) ((bound _).trans dz.le) ((bound _).trans dx.le) (before ht ut du) (before ht vt dv)
    all_goals grind
  apply enough_saved lin b sz cap clean col
  · exact fun _ a => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_insert_of_mem a))))
  · intro p hp
    rw [lows,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact two_saved p z u xz (by grind) px pu (by simp [chain,pair_comm]) (by simp [chain])
    · exact two_saved p z a yz (by grind) py pa (by simp [chain]) (by simp [chain,pair_comm])
    · exact two_saved p x y xz.symm xy (by rwa [pair_comm]) (by rwa [pair_comm])
        (by simp [chain]) (by simp [chain,pair_comm])
  intro p hp
  obtain ⟨pt,dp⟩ := mem_filter.mp hp
  rw [shape,mem_insert,mem_insert,mem_singleton] at pt
  rcases pt with rfl|rfl|rfl
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pu,by simp [chain]⟩,by simp⟩⟩
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pw,by simp [chain]⟩,by simp⟩⟩
  · omega
end EFL13M33Three.Outside.Regular.Reserve
