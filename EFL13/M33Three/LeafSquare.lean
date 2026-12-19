module
public import EFL13.M33Three.LeafThreeDone
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

/-- Four cycle edges with lists of at least two colours each. -/
theorem square (A B D E : Finset C)
    (a : 2 ≤ A.card) (b : 2 ≤ B.card) (d : 2 ≤ D.card) (e : 2 ≤ E.card) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ D, ∃ l ∈ E, i ≠ j ∧ j ≠ k ∧ k ≠ l ∧ i ≠ l := by
  have pick (S : Finset C) (h : 2 ≤ S.card) (x : C) : ∃ y ∈ S, y ≠ x := by
    obtain ⟨y,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset C).card < S.card by rw [card_singleton]; omega)
    exact ⟨y,m,fun eq => n (mem_singleton.mpr eq)⟩
  by_cases same : ∃ j ∈ B, j ∈ E
  · obtain ⟨j,hb,he⟩ := same
    obtain ⟨i,hi,ij⟩ := pick A a j
    obtain ⟨k,hk,kj⟩ := pick D d j
    exact ⟨i,hi,j,hb,k,hk,j,he,ij,kj.symm,kj,ij⟩
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  by_cases m : i ∈ B
  · obtain ⟨j,hj,ji⟩ := pick B b i
    obtain ⟨k,hk,kj⟩ := pick D d j
    obtain ⟨l,hl,lk⟩ := pick E e k
    exact ⟨i,hi,j,hj,k,hk,l,hl,ji.symm,kj.symm,lk.symm,fun eq => same ⟨i,m,eq.symm ▸ hl⟩⟩
  obtain ⟨l,hl,li⟩ := pick E e i
  obtain ⟨k,hk,kl⟩ := pick D d l
  obtain ⟨j,hj,jk⟩ := pick B b k
  exact ⟨i,hi,j,hj,k,hk,l,hl,fun eq => m (eq.symm ▸ hj),jk,kl,li.symm⟩

/-- Order of the six edges is ab, uv, au, av, bv, bu. -/
def LocalFour (A B U V : Finset C) : Prop :=
  ∃ r s i j k l : C,
    r ∉ A ∪ B ∧ s ∉ U ∪ V ∧
    i ∉ A ∪ U ∧ j ∉ A ∪ V ∧ k ∉ B ∪ V ∧ l ∉ B ∪ U ∧
    i ≠ j ∧ j ≠ k ∧ k ≠ l ∧ i ≠ l ∧
    i ≠ r ∧ j ≠ r ∧ k ≠ r ∧ l ≠ r ∧
    i ≠ s ∧ j ≠ s ∧ k ≠ s ∧ l ≠ s

theorem sameColour (A B U V : Finset C) (a : A.card ≤ 1) (b : B.card ≤ 1)
    (u : U.card ≤ 2) (v : V.card ≤ 2) (r : C) (m : r ∉ A ∪ B ∪ U ∪ V) :
    LocalFour A B U V := by
  have enough (X Y : Finset C) (l : X.card ≤ 1) (h : Y.card ≤ 2) :
      2 ≤ (insert r (X ∪ Y))ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le X Y
    have := card_insert_le r (X ∪ Y)
    omega
  obtain ⟨i,hi,j,hj,k,hk,l,hl,w⟩ := square _ _ _ _
    (enough A U a u) (enough A V a v) (enough B V b v) (enough B U b u)
  simp only [mem_compl,mem_insert,not_or] at hi hj hk hl
  simp only [mem_union,not_or] at m
  refine ⟨r,r,i,j,k,l,?_,?_,hi.2,hj.2,hk.2,hl.2,w.1,w.2.1,w.2.2.1,w.2.2.2,
    hi.1,hj.1,hk.1,hl.1,hi.1,hj.1,hk.1,hl.1⟩ <;> simp [m]

end EFL13M33Three.Outside.Regular.Leaf
