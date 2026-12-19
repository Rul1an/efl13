module
public import EFL13.M33Three.LeafFull
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem labels (d : Data Q) (f : Level Q) :
    ∃ x a b, degree Q x = 1 ∧ degree Q a = 2 ∧ degree Q b = 2 ∧ a ≠ b ∧ low Q 2 = {a,b} := by
  obtain ⟨one,two,_⟩ := sizes d f
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp two
  exact ⟨x,a,b,(mem_filter.mp (show x ∈ low Q 1 by rw [hx]; simp)).2,
    (mem_filter.mp (show a ∈ low Q 2 by rw [e]; simp)).2,
    (mem_filter.mp (show b ∈ low Q 2 by rw [e]; simp)).2,ab,e⟩

theorem complete_case (d : Data Q) (f : Level Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) (all : Complete Q) : Colorable Q := by
  obtain ⟨x,a,b,dx,da,db,ab,eq⟩ := labels d f
  obtain ⟨T,ht,_,tar⟩ := door d
  have large := (sizes d f).2.2.2
  obtain ⟨big,zero⟩ : 2 ≤ (high Q ∩ T).card ∧ (low Q 1 ∩ T).card = 0 := by
    unfold Target at tar
    omega
  have lo : ∀ p ∈ T, 2 ≤ degree Q p := by
    intro p pt
    have := d.pos p
    by_contra! h
    have m : p ∈ low Q 1 ∩ T := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,pt⟩
    rw [card_eq_zero.mp zero] at m
    exact notMem_empty _ m
  have ex : ∃ p ∈ T, degree Q p = 2 := by
    by_contra! no
    have step (p) (pt : p ∈ T) : 3 + (if p ∈ high Q then 1 else 0) ≤ degree Q p := by
      have := lo p pt
      have := no p pt
      simp only [high,mem_filter,mem_univ,true_and]
      split <;> omega
    have le := (sum_le_sum step).trans (d.flat T ht)
    rw [sum_add_distrib,sum_const,smul_eq_mul,(mem_filter.mp ht).2,← card_filter,
      filter_mem_eq_inter,inter_comm] at le
    omega
  obtain ⟨p,pt,dp⟩ := ex
  have pm : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,dp⟩
  rw [eq,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl
  · exact (frame d f dx da db ab ht pt big).full d f cov sz all
  exact (frame d f dx db da ab.symm ht pt big).full d f cov sz all

theorem Hard.choose (s : Hard Q A) (d : Data Q) (f : Level Q) :
    ∃ T x a b, Frame Q T x a b ∧ (x ∉ A ∨ a ∉ A) := by
  obtain ⟨x,a,b,dx,da,db,ab,_⟩ := labels d f
  have pick {i j} (di : degree Q i = 2) (dj : degree Q j = 2) (ij : i ≠ j) :
      ∃ T, Frame Q T x i j := by
    obtain ⟨L,hl,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({A} : Family).card < (atPt (tri Q) i).card by rw [card_singleton]; exact di.ge)
    obtain ⟨lt,il⟩ := mem_filter.mp hl
    have big := ((s.hits d lt il (mem_filter.mpr ⟨mem_univ _,di.le⟩)).2 (by simpa using ne)).1
    exact ⟨L,frame d f dx di dj ij lt il big.ge⟩
  by_cases side : x ∉ A ∨ a ∉ A
  · obtain ⟨L,r⟩ := pick da db ab
    exact ⟨L,x,a,b,r,side⟩
  push Not at side
  obtain ⟨L,r⟩ := pick db da ab.symm
  refine ⟨L,x,b,a,r,.inr ?_⟩
  intro ba
  have xa : x ≠ a := by grind
  have xb : x ≠ b := by grind
  have sub : ({x,a,b} : Line) ⊆ minor Q ∩ A := insert_subset
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,side.1⟩)
    (insert_subset (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,da.le⟩,side.2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,db.le⟩,ba⟩)))
  have le := card_le_card sub
  rw [s.count,card_eq_three.mpr ⟨x,a,b,xa,xb,ab,rfl⟩] at le
  omega
end EFL13M33Three.Outside.Regular.Leaf
