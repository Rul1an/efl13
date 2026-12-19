module
public import EFL13.M33Three.LastPick
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
structure Frame (Q : Family) (T : Line) (x y a b : Fin 13)  : Prop extends Base Q x y where
  ht : T ∈ tri Q
  out : x ∉ T
  away : y ∉ T
  atT : a ∈ T
  bt : b ∈ T
  ab : a ≠ b
  da : degree Q a = 3
  db : degree Q b = 3
  top : ∀ p ∈ T, p ≠ a → p ≠ b → degree Q p = 4
  six : Six ((tri Q).erase T)
  xa : ({x,a} : Line) ∈ pairs Q
  alt : ({y,x} : Line) ∈ pairs Q ∨ ({y,b} : Line) ∈ pairs Q

theorem two_points (d : Data Q) (f : Level Q) (s : Base Q x y) (z : Fin 13) :
    ∃ T a b, T ∈ tri Q ∧ x ∉ T ∧ y ∉ T ∧ z ∉ T ∧ a ∈ T ∧ b ∈ T ∧ a ≠ b ∧
      degree Q a = 3 ∧ degree Q b = 3 ∧
      (∀ p ∈ T, p ≠ a → p ≠ b → degree Q p = 4) ∧ Six ((tri Q).erase T) := by
  obtain ⟨L,hl,xl,yl,zl,big⟩ := pick d f s z
  have bound : (high Q \ L).card ≤ 2 := by
    have := (sizes d f).2.2.2
    have := card_sdiff_add_card_inter (high Q) L
    omega
  obtain ⟨h,hh⟩ := card_pos.mp big
  obtain ⟨highH,ht⟩ := mem_inter.mp hh
  have dh := (mem_filter.mp highH).2
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show (L.erase h).card = 2 by
    rw [card_erase_of_mem ht,(mem_filter.mp hl).2])
  obtain ⟨ah,al⟩ := mem_erase.mp (show a ∈ L.erase h by rw [eq]; simp)
  obtain ⟨bh,bl⟩ := mem_erase.mp (show b ∈ L.erase h by rw [eq]; simp)
  have da := s.rest a (by grind) (by grind)
  have db := s.rest b (by grind) (by grind)
  have le := d.flat L hl
  rw [← add_sum_erase _ _ ht,eq,sum_insert (by simp [ab]),sum_singleton] at le
  refine ⟨L,a,b,hl,xl,yl,zl,al,bl,ab,by omega,by omega,?_,
    six_after d.lin d.count13 d.flat d.top hl bound⟩
  intro p pl pa pb
  have e : p = h := by
    by_contra ne
    have m := mem_erase.mpr ⟨ne,pl⟩
    rw [eq] at m
    simp [pa,pb] at m
  rw [e]
  omega

theorem Frame.reverse_aux (d : Data Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ht : T ∈ tri Q) (away : x ∉ T) (atT : a ∈ T) (bt : b ∈ T) (ab : a ≠ b)
    (left : ({x,a} : Line) ∉ pairs Q) (right : ({x,b} : Line) ∉ pairs Q) :
    ∃ U V, U ∈ atPt (tri Q) x ∧ V ∈ atPt (tri Q) x ∧ U ≠ V ∧ a ∈ U ∧ b ∈ V := by
  obtain ⟨U,hu,xu,au⟩ := bad_pair d.lin cov cap (by grind : x ≠ a) left
  obtain ⟨V,hv,xv,bv⟩ := bad_pair d.lin cov cap (by grind : x ≠ b) right
  refine ⟨U,V,mem_filter.mpr ⟨hu,xu⟩,mem_filter.mpr ⟨hv,xv⟩,?_,au,bv⟩
  intro eq
  subst V
  have le := d.lin U (mem_filter.mp hu).1 T (mem_filter.mp ht).1 (by grind)
  have sub : ({a,b} : Line) ⊆ U ∩ T := insert_subset (mem_inter.mpr ⟨au,atT⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨bv,bt⟩))
  have := (card_le_card sub).trans le
  rw [card_pair ab] at this
  omega
end EFL13M33Three.Outside.Regular.Last
