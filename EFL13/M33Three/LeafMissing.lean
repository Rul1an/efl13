module
public import EFL13.M33Three.LeafPrice
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def Complete (Q : Family) :=
  ∀ p ∈ minor Q, ∀ q ∈ minor Q, p ≠ q → ({p,q} : Line) ∈ pairs Q

structure Hard (Q : Family) (T : Line) : Prop where
  mem : T ∈ tri Q
  count : (minor Q ∩ T).card = 2
  high1 : (high Q ∩ T).card = 1
  other : ∀ L ∈ tri Q, L ≠ T → price Q L = 0

theorem hard (d : Data Q) (f : Level Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (miss : ¬ Complete Q) : ∃ T, Hard Q T := by
  unfold Complete at miss
  push Not at miss
  obtain ⟨p,hp,q,hq,pq,absent⟩ := miss
  obtain ⟨L,hl,pl,ql⟩ := bad_pair d.lin cov cap pq absent
  have le := single_le_sum (f:=price Q) (fun _ _ => Nat.zero_le _) hl
  rw [total_price d f] at le
  have ge := card_le_card (insert_subset (mem_inter.mpr ⟨hp,pl⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq,ql⟩)))
  rw [card_pair pq] at ge
  have sz := (disjoint_load d hl).1
  have eq := joint d hl hp hq pq pl ql
  unfold price at le
  refine ⟨L,hl,by omega,by omega,?_⟩
  intro U hu ne
  have sub : ({U,L} : Family) ⊆ tri Q := insert_subset hu (singleton_subset_iff.mpr hl)
  have both := sum_le_sum_of_subset sub (f:=price Q)
  rw [sum_insert (by simp [ne]),sum_singleton,total_price d f] at both
  omega

theorem Hard.hits (s : Hard Q T) (d : Data Q) (h : A ∈ tri Q) (xA : x ∈ A)
    (lx : x ∈ minor Q) :
    (minor Q ∩ A).card + (high Q ∩ A).card = 3 ∧
      (A ≠ T → (high Q ∩ A).card = 2 ∧ (minor Q ∩ A).card = 1) := by
  by_cases eq : A = T
  · subst A
    simp [s.count,s.high1]
  have z := s.other A h eq
  have pos := card_pos.mpr (show (minor Q ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨lx,xA⟩⟩)
  have le := (disjoint_load d h).1
  unfold price at z
  omega

theorem Hard.helper (s : Hard Q T) (d : Data Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (lx : x ∈ minor Q) (ny : y ∈ normal Q) :
    ({x,y} : Line) ∈ pairs Q := by
  have dx := (mem_filter.mp lx).2
  have dy := (mem_filter.mp ny).2
  by_contra miss
  obtain ⟨L,hl,xl,yl⟩ := bad_pair d.lin cov cap (show x ≠ y by grind) miss
  have ds : Disjoint (minor Q ∩ L) (high Q ∩ L) := by
    refine disjoint_left.mpr fun p l h => ?_
    have := (mem_filter.mp (mem_inter.mp l).1).2
    have := (mem_filter.mp (mem_inter.mp h).1).2
    omega
  have sub : (minor Q ∩ L) ∪ (high Q ∩ L) ⊆ L.erase y := by
    intro p hp
    have n : p ≠ y := by
      intro eq
      subst p
      simp [minor,high,dy] at hp
    exact mem_erase.mpr ⟨n,(mem_union.mp hp).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint ds,card_erase_of_mem yl,(mem_filter.mp hl).2,
    (s.hits d hl xl lx).1] at le
  omega
end EFL13M33Three.Outside.Regular.Leaf
