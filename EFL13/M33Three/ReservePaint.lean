module
public import EFL13.M33Three.ReserveGrow
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

variable {u v a d e f : Fin 13}

theorem auxiliary (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (dx : degree Q x = 2) (ha : a ∈ helpers Q x) :
    degree Q a = 3 ∧ ({x,a} : Line) ∈ pairs Q := by
  obtain ⟨B,hb⟩ := card_pos.mp
    (show 0 < (atPt (tri Q) x).card from show 0 < degree Q x by omega)
  obtain ⟨da,_,pa⟩ := give lin cov cap (mem_filter.mp hb).1 (mem_filter.mp hb).2 ha
  exact ⟨da,pa⟩

theorem away_info (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (dx : degree Q x = 2) (ha : a ∈ away Q u v x) :
    degree Q a = 3 ∧ ({x,a} : Line) ∈ pairs Q ∧ a ≠ u ∧ a ≠ v := by
  obtain ⟨h,ne⟩ := mem_sdiff.mp ha
  obtain ⟨da,pa⟩ := auxiliary lin cov cap dx h
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨da,pa,ne⟩

set_option maxHeartbeats 1500000 in
theorem paint_six (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (b : Balanced Q)
    (s : Seat Q T u v) (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (lows : low Q 2 = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hv : v ∈ helpers Q y) (ha : a ∈ away Q u v x)
    (hd : d ∈ (away Q u v x).erase a) (he : e ∈ (away Q u v y).erase a)
    (hf : f ∈ (away Q u v z).erase a) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (flex : Flex ((tri Q).erase T) x a) : Colorable Q := by
  obtain ⟨da,pa,au,av⟩ := away_info lin cov cap dx ha
  obtain ⟨dna,md⟩ := mem_erase.mp hd
  obtain ⟨ena,me⟩ := mem_erase.mp he
  obtain ⟨fna,mf⟩ := mem_erase.mp hf
  obtain ⟨dd,pd,dnu,dnv⟩ := away_info lin cov cap dx md
  obtain ⟨dE,pe,enu,env⟩ := away_info lin cov cap dy me
  obtain ⟨dF,pf,fnu,fnv⟩ := away_info lin cov cap dz mf
  obtain ⟨du,pu⟩ := auxiliary lin cov cap dz (s.any z (mem_filter.mpr ⟨mem_univ _,dz⟩))
  obtain ⟨dv,pv⟩ := auxiliary lin cov cap dy hv
  have uv := s.uv
  let R := (tri Q).erase T
  have bound (p) : (atPt R p).card ≤ degree Q p :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have col : Six (sixEdges R x y z a d e f u v) := by
    apply six_ok flex ((bound _).trans dx.le) ((bound _).trans dy.le) ((bound _).trans dz.le)
      ((bound _).trans dd.le) ((bound _).trans dE.le) ((bound _).trans dF.le)
      (before s.ht s.ut du) (before s.ht s.vt dv)
    all_goals grind
  apply enough_saved lin b sz cap s.clean col
  · intro B hb
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hb)))))
  · intro p hp
    rw [lows,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact two_saved p a d (by grind) dna.symm pa pd (by simp [sixEdges,grow]) (by simp [sixEdges,grow])
    · exact two_saved p v e (by grind) env.symm pv pe (by simp [sixEdges,grow]) (by simp [sixEdges,grow])
    · exact two_saved p u f (by grind) fnu.symm pu pf (by simp [sixEdges,grow]) (by simp [sixEdges,grow])
  intro p hp
  obtain ⟨pt,dp⟩ := mem_filter.mp hp
  rcases s.only p pt dp with rfl|rfl
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pu,by simp [sixEdges,grow]⟩,by simp⟩⟩
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨pv,by simp [sixEdges,grow]⟩,by simp⟩⟩
end EFL13M33Three.Outside.Regular.Reserve
