module
public import EFL13.M33Three.LastFrame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem select (d : Data Q) (f : Level Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) : ∃ T x y a b, Frame Q T x y a b := by
  obtain ⟨x,y,s⟩ := base d f
  have one : (atPt (tri Q) x).card = 1 := s.dx
  have two : (atPt (tri Q) y).card = 2 := s.dy
  by_cases pair : ({y,x} : Line) ∈ pairs Q
  · obtain ⟨T,a,b,ht,xt,yt,_,atT,bt,ab,da,db,top,six⟩ := two_points d f s x
    by_cases pa : ({x,a} : Line) ∈ pairs Q
    · exact ⟨T,x,y,a,b,s,ht,xt,yt,atT,bt,ab,da,db,top,six,pa,.inl pair⟩
    have pb : ({x,b} : Line) ∈ pairs Q := by
      by_contra no
      obtain ⟨U,V,hu,hv,uv,_⟩ := Frame.reverse_aux d cov cap ht xt atT bt ab pa no
      exact uv (card_le_one.mp one.le U hu V hv)
    exact ⟨T,x,y,b,a,s,ht,xt,yt,bt,atT,ab.symm,db,da,
      fun p pt pb pa => top p pt pa pb,six,pb,.inl pair⟩
  obtain ⟨L,hl,yl,xl⟩ := bad_pair d.lin cov cap s.xy.symm pair
  obtain ⟨z,zl,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Line).card < L.card by rw [card_pair s.xy,(mem_filter.mp hl).2]; decide)
  have eq : ({z,x,y} : Line) = L := eq_of_subset_of_card_le
    (insert_subset zl (insert_subset xl (singleton_subset_iff.mpr yl)))
    (by rw [card_insert_of_notMem out,card_pair s.xy,(mem_filter.mp hl).2])
  obtain ⟨T,a,b,ht,xt,yt,zt,atT,bt,ab,da,db,top,six⟩ := two_points d f s z
  have clean {p} (pt : p ∈ T) : p ∉ L := by
    rw [← eq,mem_insert,mem_insert,mem_singleton]
    grind
  have real {p} (pt : p ∈ T) : ({x,p} : Line) ∈ pairs Q := by
    by_contra no
    obtain ⟨U,hu,xu,pu⟩ := bad_pair d.lin cov cap (by grind : x ≠ p) no
    have same : U = L := card_le_one.mp one.le U (mem_filter.mpr ⟨hu,xu⟩) L
      (mem_filter.mpr ⟨hl,xl⟩)
    exact clean pt (same ▸ pu)
  by_cases pb : ({y,b} : Line) ∈ pairs Q
  · exact ⟨T,x,y,a,b,s,ht,xt,yt,atT,bt,ab,da,db,top,six,real atT,.inr pb⟩
  have pa : ({y,a} : Line) ∈ pairs Q := by
    by_contra no
    obtain ⟨U,V,hu,hv,uv,au,bv⟩ := Frame.reverse_aux d cov cap ht yt atT bt ab no pb
    have lu : L ≠ U := fun e => clean atT (e.symm ▸ au)
    have lv : L ≠ V := fun e => clean bt (e.symm ▸ bv)
    have sub : ({L,U,V} : Family) ⊆ atPt (tri Q) y := insert_subset (mem_filter.mpr ⟨hl,yl⟩)
      (insert_subset hu (singleton_subset_iff.mpr hv))
    have := card_le_card sub
    rw [card_eq_three.mpr ⟨L,U,V,lu,lv,uv,rfl⟩,two] at this
    omega
  exact ⟨T,x,y,b,a,s,ht,xt,yt,bt,atT,ab.symm,db,da,
    fun p pt pb pa => top p pt pa pb,six,real bt,.inr pa⟩
end EFL13M33Three.Outside.Regular.Last
