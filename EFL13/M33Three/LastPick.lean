module
public import EFL13.M33Three.LeafClose
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def Level (Q : Family) := hist Q = (0,1,1,8,3)

theorem sizes (d : Data Q) (f : Level Q) :
    (low Q 1).card = 1 ∧ (low Q 2).card = 1 ∧ (normal Q).card = 8 ∧ (high Q).card = 3 := by
  rw [number d.top]
  simp only [Level,hist,Prod.mk.injEq] at f
  exact f.2

structure Base (Q : Family) (x y : Fin 13) : Prop where
  dx : degree Q x = 1
  dy : degree Q y = 2
  xy : x ≠ y
  rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p

theorem base (d : Data Q) (f : Level Q) : ∃ x y, Base Q x y := by
  obtain ⟨one,two,_⟩ := sizes d f
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have dx := (mem_filter.mp (show x ∈ low Q 1 by rw [hx]; simp)).2
  have dy := (mem_filter.mp (show y ∈ low Q 2 by rw [hy]; simp)).2
  refine ⟨x,y,dx,dy,by grind,?_⟩
  intro p px py
  have := d.pos p
  have ne1 : degree Q p ≠ 1 := fun e => px (mem_singleton.mp
    (hx ▸ (show p ∈ low Q 1 from mem_filter.mpr ⟨mem_univ _,e⟩)))
  have ne2 : degree Q p ≠ 2 := fun e => py (mem_singleton.mp
    (hy ▸ (show p ∈ low Q 2 from mem_filter.mpr ⟨mem_univ _,e⟩)))
  omega

theorem pick (d : Data Q) (f : Level Q) (s : Base Q x y) (z : Fin 13) :
    ∃ T ∈ tri Q, x ∉ T ∧ y ∉ T ∧ z ∉ T ∧ 1 ≤ (high Q ∩ T).card := by
  by_contra! no
  have step (L) (hl : L ∈ tri Q) :
      (high Q ∩ L).card ≤ 2 * (if x ∈ L then 1 else 0) +
        2 * (if y ∈ L then 1 else 0) + (if z ∈ L then 1 else 0) := by
    have le := (Leaf.disjoint_load d hl).1
    have cost := (Leaf.disjoint_load d hl).2
    by_cases xl : x ∈ L
    · rw [ite_eq_left xl]
      omega
    by_cases yl : y ∈ L
    · rw [ite_eq_left yl]
      omega
    have small : (Leaf.minor Q ∩ L).card = 0 := by
      by_contra! h
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨mp,pl⟩ := mem_inter.mp hp
      have := s.rest p (by grind) (by grind)
      have := (mem_filter.mp mp).2
      omega
    by_cases zl : z ∈ L
    · rw [ite_eq_left zl]
      omega
    have := no L hl xl yl zl
    omega
  have big (p) (hp : p ∈ high Q) : degree Q p = 4 := le_antisymm (d.top p) (mem_filter.mp hp).2
  have h := sum_le_sum step
  rw [← incidence,sum_congr rfl big,sum_const,smul_eq_mul,(sizes d f).2.2.2,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter,← card_filter] at h
  change 3 * 4 ≤ 2 * degree Q x + 2 * degree Q y + degree Q z at h
  have := s.dx
  have := s.dy
  have := d.top z
  omega
end EFL13M33Three.Outside.Regular.Last
