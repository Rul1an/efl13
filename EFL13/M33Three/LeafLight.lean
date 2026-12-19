module
public import EFL13.M33Three.LeafLoop
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

def busy (Q : Family) (c : Line → C) := univ.filter (fun i => 3 ≤ (groupOf Q c i).card)

theorem weight (c : Line → C) (hi : count Q 3 ≤ 11) :
    (busy Q c).card ≤ 3 ∧ (3 ≤ (busy Q c).card → ∃ j, (groupOf Q c j).card = 0) := by
  let G := busy Q c
  have mass : (∑ i, (groupOf Q c i).card) = (tri Q).card := by
    have eq : (∑ i, (groupOf Q c i).card) =
        ((tri Q).filter fun T => c T ∈ (univ : Finset C)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    simpa using eq
  rw [← sum_add_sum_compl G] at mass
  have low := sum_le_sum (s:=G)
    (fun i h => (show 3 ≤ (groupOf Q c i).card from (mem_filter.mp h).2))
  rw [sum_const,smul_eq_mul] at low
  change (tri Q).card ≤ 11 at hi
  change G.card ≤ 3 ∧ (3 ≤ G.card → _)
  refine ⟨by omega,?_⟩
  intro big
  by_contra! no
  have l := sum_le_sum (s:=Gᶜ) (fun j _ => (show 1 ≤ (groupOf Q c j).card from Nat.one_le_iff_ne_zero.mpr (no j)))
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at l
  omega

theorem light (hi : count Q 3 ≤ 11) (six : Six (tri Q)) :
    ∃ (c : Line → C) (T : Finset C), Paint (tri Q) c ∧ 4 ≤ T.card ∧
      ∀ i ∈ T, (zoneOf Q c i).card ≤ 6 := by
  suffices more : ∃ b : Line → C, Paint (tri Q) b ∧ (busy Q b).card ≤ 2 by
    obtain ⟨b,hb,le⟩ := more
    refine ⟨b,(busy Q b)ᶜ,hb,by rw [card_compl,Fintype.card_fin]; omega,?_⟩
    intro i hi
    have no : ¬ 3 ≤ (groupOf Q b i).card := fun h =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := (population hb i).1
    omega
  obtain ⟨c,ok,small⟩ := balance (show count Q 3 ≤ 12 by omega) six
  obtain ⟨maxi,free⟩ := weight c hi
  by_cases done : (busy Q c).card ≤ 2
  · exact ⟨c,ok,done⟩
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
  refine ⟨b,?_,?_⟩
  · intro X hx Y hy ne meet
    unfold b
    split_ifs with a d d
    · exact (ne (a.trans d.symm)).elim
    · exact (miss _ hy).symm
    · exact miss _ hx
    exact ok X hx Y hy ne meet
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

end EFL13M33Three.Outside.Regular.Leaf
