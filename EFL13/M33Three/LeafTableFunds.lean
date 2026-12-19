module
public import EFL13.M33Three.LeafTableRect
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def paid (B : ι → ι → Option C) (a : ι) :=
  (assigned B a).image fun b => (B a b).getD 0

def credit (F : ι → Finset C) (B : ι → ι → Option C) (a : ι) :=
  pale \ (F a ∪ paid B a)

theorem spent (m : B a b = some i) : i ∈ paid B a :=
  mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by simp [m]⟩,by simp [m]⟩

theorem creditBound (F : ι → Finset C) (B : ι → ι → Option C) (a : ι)
    (darkEdge : (F a).card = 0 → ∃ b, ∃ i ∉ pale, B a b = some i) :
    5 ≤ 2 * (F a).card + (assigned B a).card + (credit F B a).card := by
  let S := F a ∪ paid B a
  have room : S.card ≤ (F a).card + (assigned B a).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have size : pale.card = 4 := by decide
  have left : (credit F B a).card = pale.card - (pale ∩ S).card := by
    change (pale \ S).card = _
    rw [← sdiff_inter_self_right,inter_comm S pale,card_sdiff_of_subset inter_subset_left]
  have sub : pale ∩ S ⊆ S := inter_subset_right
  by_cases zero : (F a).card = 0
  · obtain ⟨b,i,n,e⟩ := darkEdge zero
    have lt : (pale ∩ S).card < S.card := card_lt_card
      ⟨sub,fun g => n (mem_inter.mp (g (mem_union_right _ (spent e)))).1⟩
    omega
  have := card_le_card sub
  omega

theorem fewRows (A : Finset ι) (few : A.card ≤ 2)
    (symm : ∀ a b, B a b = B b a)
    (edge : ∀ a b, B a b ≠ none → G a b)
    (free : ∀ a b i, B a b = some i → i ∉ F a)
    (proper : ∀ a b d i, B a b = some i → B a d = some i → b = d)
    (gap : ∀ a b d, G a b → G a d → B a b = none → B a d = none → b = d)
    (full : ∀ a ∈ A, ∀ b, G a b → B a b ≠ none)
    (darkEdge : ∀ a ∈ A, (F a).card = 0 → ∃ b, ∃ i ∉ pale, B a b = some i)
    (other : ∀ a ∉ A, 5 ≤ 2 * (F a).card + (assigned B a).card) : Works G F pale := by
  classical
  let W := fun a => if a ∈ A then credit F B a else ∅
  have info (a i) (m : i ∈ W a) : a ∈ A ∧ i ∈ pale ∧ i ∉ F a ∧ i ∉ paid B a := by
    by_cases h : a ∈ A
    · simp [W,h,credit] at m
      exact ⟨h,m⟩
    simp [W,h] at m
  refine ⟨B,W,symm,edge,?_,proper,?_,gap,?_,?_,?_⟩
  · intro a b i e
    exact ⟨free a b i e,fun m => (info a i m).2.2.2 (spent e)⟩
  · intro a
    by_cases h : a ∈ A
    · simpa only [W,ite_eq_left h] using creditBound F B a (darkEdge a h)
    exact (other a h).trans (Nat.le_add_right _ _)
  · intro a b g n
    exact ite_eq_right (fun h => full _ h b g n)
  · intro a i m
    exact ⟨(info a i m).2.1,(info a i m).2.2.1⟩
  intro i
  exact (card_le_card (fun a m => (info a i (mem_filter.mp m).2).1)).trans few

end Table
end EFL13M33Three.Outside.Regular.Leaf
