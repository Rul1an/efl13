module
public import EFL13.M33Three.LeafMissing
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
structure Frame (Q : Family) (T : Line) (x a b : Fin 13) : Prop where
  dx : degree Q x = 1
  da : degree Q a = 2
  db : degree Q b = 2
  xa : x ≠ a
  xb : x ≠ b
  ab : a ≠ b
  above : ∀ p, p ≠ x → p ≠ a → p ≠ b → 3 ≤ degree Q p
  ht : T ∈ tri Q
  atT : a ∈ T
  rest : ∀ p ∈ T, p ≠ a → degree Q p = 4
  six : Six ((tri Q).erase T)

theorem frame (d : Data Q) (f : Level Q) (dx : degree Q x = 1) (da : degree Q a = 2)
    (db : degree Q b = 2) (ab : a ≠ b) (ht : T ∈ tri Q) (atT : a ∈ T)
    (big : 2 ≤ (high Q ∩ T).card) : Frame Q T x a b := by
  obtain ⟨one,two,_,many⟩ := sizes d f
  have eq1 : low Q 1 = {x} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show x ∈ low Q 1 from mem_filter.mpr ⟨mem_univ _,dx⟩))
    (by rw [one,card_singleton])).symm
  have eq2 : low Q 2 = {a,b} := (eq_of_subset_of_card_le
    (insert_subset (show a ∈ low Q 2 from mem_filter.mpr ⟨mem_univ _,da⟩)
      (singleton_subset_iff.mpr (show b ∈ low Q 2 from mem_filter.mpr ⟨mem_univ _,db⟩)))
    (by rw [two,card_pair ab])).symm
  have cut : (high Q \ T).card ≤ 2 := by
    have := card_sdiff_add_card_inter (high Q) T
    omega
  refine ⟨dx,da,db,by grind,by grind,ab,?_,ht,atT,?_,six_after d.lin d.count13 d.flat d.top ht cut⟩
  · intro p px pa pb
    by_contra! h
    have m : p ∈ minor Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [minor_eq d,eq1,eq2] at m
    simp [px,pa,pb] at m
  have sub : high Q ∩ T ⊆ T.erase a := by
    intro p hp
    obtain ⟨hh,pt⟩ := mem_inter.mp hp
    have := (mem_filter.mp hh).2
    exact mem_erase.mpr ⟨by grind,pt⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem atT,(mem_filter.mp ht).2]; omega)
  intro p pt pa
  exact le_antisymm (d.top p) (mem_filter.mp (mem_inter.mp
    (show p ∈ high Q ∩ T by rw [eq]; exact mem_erase.mpr ⟨pa,pt⟩)).1).2

theorem Frame.apply (s : Frame Q T x a b) (d : Data Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (ok : Six S) (sub : (tri Q).erase T ⊆ S)
    (sx : 3 ≤ (atPt (pairs Q ∩ S) x).card) (sa : 3 ≤ (atPt (pairs Q ∩ S) a).card)
    (sb : 2 ≤ (atPt (pairs Q ∩ S) b).card) : Colorable Q := by
  have out : x ∉ T := fun h => by have := s.rest x h s.xa; have := s.dx; omega
  apply finish7 d s.ht out sz ok sub
  intro p
  by_cases px : p = x
  · subst p
    rw [s.dx,ite_eq_right out,ite_eq_left rfl]
    omega
  by_cases pa : p = a
  · subst p
    rw [s.da,ite_eq_left s.atT]
    omega
  by_cases pt : p ∈ T
  · rw [s.rest p pt pa,ite_eq_left pt]
    omega
  rw [ite_eq_right pt]
  by_cases pb : p = b
  · subst p
    rw [s.db]
    omega
  have := s.above p px pa pb
  omega
end EFL13M33Three.Outside.Regular.Leaf
