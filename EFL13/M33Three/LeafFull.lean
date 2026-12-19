module
public import EFL13.M33Three.LeafFrame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem fresh (d : Data Q) (f : Level Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (dx : degree Q x ≤ 2) (y : Fin 13) :
    ∃ u, u ≠ y ∧ degree Q u = 3 ∧ ({x,u} : Line) ∈ pairs Q := by
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt (tri Q) x).card from d.pos x)
  obtain ⟨m,xl⟩ := mem_filter.mp hl
  have n := (sizes d f).2.2.1
  have sm : 2 ≤ (helpers Q x).card := by
    have le : normal Q ∩ support Q x ⊆ (support Q x).erase x := by
      intro p hp
      have := (mem_filter.mp (mem_inter.mp hp).1).2
      exact mem_erase.mpr ⟨by grind,(mem_inter.mp hp).2⟩
    have bound := card_le_card le
    rw [card_erase_of_mem (in_support m xl xl),support_size d.lin x (d.pos x)] at bound
    have := card_sdiff_add_card_inter (normal Q) (support Q x)
    unfold helpers
    omega
  obtain ⟨u,hu,uy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Line).card < (helpers Q x).card by rw [card_singleton]; omega)
  obtain ⟨du,_,pu⟩ := give d.lin cov cap m xl hu
  exact ⟨u,by simpa using uy,du,pu⟩

theorem Frame.bounds (s : Frame Q T x a b) :
    (atPt ((tri Q).erase T) x).card ≤ 1 ∧ (atPt ((tri Q).erase T) a).card ≤ 1 ∧
      (atPt ((tri Q).erase T) b).card ≤ 2 := by
  refine ⟨(smaller T Q x).trans s.dx.le,?_,(smaller T Q b).trans s.db.le⟩
  have eq : atPt ((tri Q).erase T) a = (atPt (tri Q) a).erase T := by ext; simp [atPt]; tauto
  rw [eq,card_erase_of_mem (show T ∈ atPt (tri Q) a from mem_filter.mpr ⟨s.ht,s.atT⟩)]
  change degree Q a - 1 ≤ 1
  rw [s.da]

theorem Frame.full (s : Frame Q T x a b) (d : Data Q) (f : Level Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : Complete Q) : Colorable Q := by
  have cap (L) (hl : L ∈ Q) : L.card ≤ 3 := by have := sz L hl; omega
  obtain ⟨u,_,du,pu⟩ := fresh d f cov cap s.da.le a
  obtain ⟨v,vu,dv,pv⟩ := fresh d f cov cap (s.dx.le.trans (by decide)) u
  have dx := s.dx
  have da := s.da
  have db := s.db
  have ne {i j} (h : degree Q i ≤ 2) (e : degree Q j = 3) : i ≠ j := by grind
  have lx : x ∈ minor Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have la : a ∈ minor Q := mem_filter.mpr ⟨mem_univ _,da.le⟩
  have lb : b ∈ minor Q := mem_filter.mpr ⟨mem_univ _,db.le⟩
  let R := (tri Q).erase T
  obtain ⟨mx,ma,mb⟩ := s.bounds
  have one := add_pair (x:=a) (y:=u) s.six (by have := (smaller T Q u).trans du.le; omega)
  have xu := ne (by omega : degree Q x ≤ 2) du
  have two := add_pair (x:=x) (y:=v) one (by
    rw [finite_elsewhere s.xa xu,finite_elsewhere (ne da.le dv).symm vu]
    have := (smaller T Q v).trans dv.le
    omega)
  have six := tri_add (x:=x) (y:=a) (z:=b) two
    (plus _ _ _ 1 (by rwa [finite_elsewhere s.xa xu]))
    (by rw [finite_elsewhere s.xa.symm (ne da.le dv)]; exact plus R a {a,u} 1 ma)
    (by rwa [finite_elsewhere s.xb.symm (ne db.le dv),finite_elsewhere s.ab.symm (ne db.le du)])
  apply s.apply d sz six
  · intro L hl; simp [hl]
  · apply three_saved x a b v s.xa s.xb s.ab (ne da.le dv) (ne db.le dv)
      (all x lx a la s.xa) (all x lx b lb s.xb) pv <;> simp [pair_comm]
  · apply three_saved a x b u s.xa.symm s.ab s.xb xu (ne db.le du)
      (all a la x lx s.xa.symm) (all a la b lb s.ab) pu <;> simp [pair_comm]
  apply two_saved b x a s.xb.symm s.xa
    (all b lb x lx s.xb.symm) (all b lb a la s.ab.symm) <;> simp [pair_comm]
end EFL13M33Three.Outside.Regular.Leaf
