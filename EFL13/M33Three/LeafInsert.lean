module
public import EFL13.M33Three.LeafOrder
public import EFL13.M33Three.LeafPrice
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem four_normals (d : Data Q) (f : Level Q) :
    ∃ r s u v, r ∈ normal Q ∧ s ∈ normal Q ∧ u ∈ normal Q ∧ v ∈ normal Q ∧
      r ≠ s ∧ r ≠ u ∧ r ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v := by
  have n := (sizes d f).2.2.1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (normal Q).card by omega)
  obtain ⟨s,hs,sr⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r} : Line).card < (normal Q).card by rw [card_singleton]; omega)
  obtain ⟨u,hu,uo⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,s} : Line).card < (normal Q).card by
      have := card_insert_le r ({s} : Line)
      rw [card_singleton] at this
      omega)
  obtain ⟨v,hv,vo⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,s,u} : Line).card < (normal Q).card by
      have := card_insert_le r ({s,u} : Line)
      have := card_insert_le s ({u} : Line)
      rw [card_singleton] at this
      omega)
  simp only [mem_insert,mem_singleton] at sr uo vo
  exact ⟨r,s,u,v,hr,hs,hu,hv,by grind⟩

set_option maxHeartbeats 800000 in
theorem insert_all (d : Data Q) (f : Level Q)
    (ok : Six ((tri Q).erase T))
    (mx : (atPt ((tri Q).erase T) x).card ≤ 1) (mp : (atPt ((tri Q).erase T) p).card ≤ 1)
    (mq : (atPt ((tri Q).erase T) q).card ≤ 2)
    (lx : x ∈ minor Q) (lp : p ∈ minor Q) (lq : q ∈ minor Q)
    (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (px : ({x,p} : Line) ∈ pairs Q) (qx : ({x,q} : Line) ∈ pairs Q)
    (all : ∀ i ∈ minor Q, ∀ j ∈ normal Q, ({i,j} : Line) ∈ pairs Q) :
    ∃ R, Six R ∧ (tri Q).erase T ⊆ R ∧ 3 ≤ (atPt (pairs Q ∩ R) x).card ∧
      3 ≤ (atPt (pairs Q ∩ R) p).card ∧ 2 ≤ (atPt (pairs Q ∩ R) q).card := by
  obtain ⟨r,s,i,j,hr,hs,hi,hj,rs,ri,rj,si,sj,ij⟩ := four_normals d f
  have ne {i j} (li : i ∈ minor Q) (nj : j ∈ normal Q) : i ≠ j := by
    have := (mem_filter.mp li).2
    have := (mem_filter.mp nj).2
    grind
  let L := (tri Q).erase T
  have norm {u} (hu : u ∈ normal Q) : (atPt L u).card ≤ 3 :=
    (smaller T Q u).trans (mem_filter.mp hu).2.le
  let R := insert ({p,s} : Line) (insert ({p,r} : Line) L)
  have old : Six R := by
    have first : Six (insert {p,r} L) := add_pair ok (by
      have := norm hr
      change (atPt L p).card ≤ 1 at mp
      omega)
    apply add_pair first
    rw [finite_elsewhere (ne lp hs).symm rs.symm]
    have := plus L p {p,r} 1 mp
    have := norm hs
    omega
  obtain ⟨c,hc⟩ := old
  obtain ⟨u,v,choice,pick⟩ := orient (s:=fun n => (atPt R n).image c) p i j
  have hu : u ∈ normal Q := by grind
  have hv : v ∈ normal Q := by grind
  have uv : u ≠ v := by grind
  have post {k} (hk : k ∈ normal Q) (kr : k ≠ r) (ks : k ≠ s) :
      (atPt R k).card ≤ 3 := by
    unfold R
    rw [finite_elsewhere (ne lp hk).symm ks,finite_elsewhere (ne lp hk).symm kr]
    exact norm hk
  have star := attach (x:=x) (p:=p) (q:=q) hc
    (by unfold R; rwa [finite_elsewhere xp (ne lx hs),finite_elsewhere xp (ne lx hr)])
    (plus _ _ _ 2 (plus L p {p,r} 1 mp))
    (by unfold R; rwa [finite_elsewhere pq.symm (ne lq hs),finite_elsewhere pq.symm (ne lq hr)])
    (post hu (by grind) (by grind)) (post hv (by grind) (by grind))
    xq (ne lx hv) pq (ne lp hv) (ne lq hu).symm uv pick
  refine ⟨_,star,?_,?_,?_,?_⟩
  · intro l hl; simp [R,L,hl]
  · apply three_saved x p q u xp xq pq (ne lp hu) (ne lq hu) px qx (all x lx u hu) <;> simp
  · apply three_saved p x r s xp.symm (ne lp hr) (ne lx hr) (ne lx hs) rs
      (by rw [pair_comm]; exact px) (all p lp r hr) (all p lp s hs) <;> simp [R,pair_comm]
  apply two_saved q x v xq.symm (ne lx hv)
    (by rw [pair_comm]; exact qx) (all q lq v hv) <;> simp [pair_comm]
end EFL13M33Three.Outside.Regular.Leaf
