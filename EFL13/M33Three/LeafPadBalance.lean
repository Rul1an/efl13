module
public import EFL13.M33Three.LeafSharpSingle
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
theorem even (hi : count Q 3 ≤ 11) (six : Six (tri Q)) :
    ∃ c, Paint (tri Q) c ∧ (∀ i, (zoneOf Q c i).card ≤ 9) ∧ (busy Q c).card ≤ 2 := by
  obtain ⟨c,ok,small⟩ := balance (show count Q 3 ≤ 12 by omega) six
  obtain ⟨maxi,free⟩ := weight c hi
  by_cases done : (busy Q c).card ≤ 2
  · exact ⟨c,ok,small,done⟩
  obtain ⟨j,hj⟩ := free (by omega)
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < (busy Q c).card)
  have low := (mem_filter.mp m).2
  have high : (groupOf Q c i).card ≤ 3 := by
    have := small i
    have := (population ok i).1
    omega
  obtain ⟨U,hu⟩ := card_pos.mp (by omega : 0 < (groupOf Q c i).card)
  let b := fun X => if X = U then j else c X
  have miss (X) (x : X ∈ tri Q) : c X ≠ j := by
    intro bad
    have : 0 < (groupOf Q c j).card := card_pos.mpr ⟨X,mem_filter.mpr ⟨x,bad⟩⟩
    omega
  have good : Paint (tri Q) b := by
    intro X hx Y hy ne meet
    unfold b
    split_ifs with a d d
    · exact (ne (a.trans d.symm)).elim
    · exact (miss _ hy).symm
    · exact miss _ hx
    exact ok X hx Y hy ne meet
  refine ⟨b,good,?_,?_⟩
  · intro k
    have le : (groupOf Q b k).card ≤ 3 := by
      by_cases kj : k = j
      · have sub : groupOf Q b k ⊆ {U} := by
          intro X x
          obtain ⟨a,t⟩ := mem_filter.mp x
          by_cases eq : X = U
          · exact mem_singleton.mpr eq
          exact (miss X a (by simpa [b,eq,kj] using t)).elim
        exact (card_le_card sub).trans (by simp)
      have sub : groupOf Q b k ⊆ groupOf Q c k := by
        intro X x
        obtain ⟨a,t⟩ := mem_filter.mp x
        have ne : X ≠ U := by rintro rfl; simp [b,Ne.symm kj] at t
        exact mem_filter.mpr ⟨a,by simpa [b,ne] using t⟩
      have := small k
      have := (population ok k).1
      have := card_le_card sub
      omega
    have := (population good k).1
    omega
  have sub : busy Q b ⊆ (busy Q c).erase i := by
    intro k hk
    have big := (mem_filter.mp hk).2
    have kj : k ≠ j := by
      rintro rfl
      have le : groupOf Q b k ⊆ {U} := by
        intro X x
        obtain ⟨a,t⟩ := mem_filter.mp x
        by_cases eq : X = U
        · exact mem_singleton.mpr eq
        exact (miss X a (by simpa [b,eq] using t)).elim
      have := card_le_card le
      rw [card_singleton] at this
      omega
    have sub : groupOf Q b k ⊆ (groupOf Q c k).erase U := by
      intro X x
      obtain ⟨a,t⟩ := mem_filter.mp x
      have ne : X ≠ U := by rintro rfl; simp [b,Ne.symm kj] at t
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨a,by simpa [b,ne] using t⟩⟩
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,big.trans (card_le_card (sub.trans (erase_subset _ _)))⟩⟩
    intro e
    have n := big.trans (card_le_card sub)
    rw [e,card_erase_of_mem hu] at n
    omega
  have le := card_le_card sub
  rw [card_erase_of_mem m] at le
  omega


end Pad
end EFL13M33Three.Outside.Regular.Leaf
