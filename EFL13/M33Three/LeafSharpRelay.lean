module
public import EFL13.M33Three.LeafSharpTransfer
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem Transfer.room (r : Transfer Q p L H R) (lin : Linear Q)
    (low : ∀ x, x ≠ p → 2 ≤ degree Q x) : Room H R := by
  intro x
  by_cases ne : x = p
  · subst x
    have := r.centre
    omega
  have := low x ne
  have := r.left x ne
  have := r.right x ne
  have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
  split_ifs at * <;> omega

theorem Transfer.framed (r : Transfer Q p L H R) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (s : Plate Q L) : Framed R := by
  obtain ⟨a,b,u,v,eq,_,_,du,dv⟩ := s.shape
  refine ⟨∅,⟨by simp,by simp,by simp⟩,a,b,?_⟩
  intro x hx _
  have ne : x ≠ p := by rintro rfl; have := r.centre; omega
  have l := low x ne
  have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
  have hits := r.left x ne
  have two : degree Q x = 2 := by split at hits <;> omega
  have := eight lin cov cap two
  have m : x ∈ L := by by_contra miss; rw [ite_eq_right miss] at hits; omega
  rw [eq] at m
  simp only [mem_insert,mem_singleton] at m
  grind

theorem Transfer.many (r : Transfer Q p L H R) (one : degree Q p = 1)
    (s : Plate Q L) (num : 4 ≤ (high Q).card) : 5 ≤ (ready H).card := by
  obtain ⟨a,b,u,v,eq,da,db,du,dv⟩ := s.shape
  have ab : a ≠ b := by
    rintro rfl
    have h := s.size
    rw [eq,insert_idem] at h
    have := card_insert_le a ({u,v} : Line)
    have := card_insert_le u ({v} : Line)
    rw [card_singleton] at this
    omega
  have inside (x) (hx : x ∈ L) (dx : degree Q x = 2) : x ∈ ready H := by
    have e := r.right x (by grind)
    rw [ite_eq_left hx] at e
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have ma := inside a (by simp [eq]) da
  have mb := inside b (by simp [eq]) db
  let D := ((ready H).erase a).erase b
  have len : D.card = (ready H).card - 2 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,mb⟩),card_erase_of_mem ma]
    omega
  have outside (x) (hx : x ∈ high Q) (out : x ∉ L) : x ∈ D := by
    have dx := (mem_filter.mp hx).2
    have e := r.right x (by grind)
    rw [ite_eq_right out] at e
    exact mem_erase.mpr ⟨by grind,mem_erase.mpr ⟨by grind,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  rcases dv with two|four
  · have sub : high Q ⊆ insert u (insert v D) := by
      intro x hx
      have dx := (mem_filter.mp hx).2
      by_cases m : x ∈ L
      · rw [eq] at m
        simp only [mem_insert,mem_singleton] at m ⊢
        grind
      exact mem_insert_of_mem (mem_insert_of_mem (outside x hx m))
    have := card_le_card sub
    have := card_insert_le u (insert v D)
    have := card_insert_le v D
    omega
  have sub : high Q ⊆ insert u D := by
    intro x hx
    have dx := (mem_filter.mp hx).2
    by_cases m : x ∈ L
    · rw [eq] at m
      simp only [mem_insert,mem_singleton] at m ⊢
      grind
    exact mem_insert_of_mem (outside x hx m)
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
