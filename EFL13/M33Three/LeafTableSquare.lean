module
public import EFL13.M33Three.LeafTableShuffle
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def sq (a b c d e f : C) : I4 → I4 → C :=
  quad (quad a a b c) (quad a a d e) (quad b d a f) (quad c e f a)

def RowOK (S : Finset C) (a b c : C) :=
  a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem sqRows {F : I4 → Finset C} {a b c d e f : C}
    (h0 : RowOK (F 0) a b c) (h1 : RowOK (F 1) a d e)
    (h2 : RowOK (F 2) b d f) (h3 : RowOK (F 3) c e f) :
    (∀ x y, sq a b c d e f x y = sq a b c d e f y x) ∧
    (∀ x y, x ≠ y → sq a b c d e f x y ∉ F x) ∧
    (∀ x y z, x ≠ y → x ≠ z → sq a b c d e f x y = sq a b c d e f x z → y = z) := by
  unfold RowOK at *
  refine ⟨?_,?_,?_⟩
  · intro x y
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;> rfl
  · intro x y n
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
      simp [sq,quad] at n ⊢
    all_goals grind only
  intro x y z n m k
  rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
    rcases index4 z with rfl|rfl|rfl|rfl <;> first | rfl | simp [sq,quad] at n m k
  all_goals grind only

theorem square {G : I4 → I4 → Prop} {F : I4 → Finset C} {a b c d e f : C}
    (h : Local G F) (size : ∀ i, 1 ≤ (F i).card)
    (h0 : RowOK (F 0) a b c) (h1 : RowOK (F 1) a d e)
    (h2 : RowOK (F 2) b d f) (h3 : RowOK (F 3) c e f)
    (colour : ∀ x y, x ≠ y → ¬ G x y → sq a b c d e f x y ∈ pale)
    (apart : ∀ x y z w, x ≠ y → z ≠ w → ¬ G x y → ¬ G z w →
      x ≠ z → x ≠ w → y ≠ z → y ≠ w → sq a b c d e f x y ≠ sq a b c d e f z w) :
    Works G F pale := by
  obtain ⟨s,r,t⟩ := sqRows h0 h1 h2 h3
  apply virtual h size (f:=sq a b c d e f)
  refine ⟨s,r,t,colour,?_⟩
  intro x y z w n m u v k
  by_cases a1 : x = z
  · exact .inl a1
  by_cases b1 : x = w
  · exact .inr b1
  by_cases a2 : y = z
  · subst z
    exact .inr (t y x w n.symm m ((s y x).trans k))
  by_cases b2 : y = w
  · subst w
    exact .inl (t y x z n.symm m.symm (((s y x).trans k).trans (s z y)))
  exact (apart x y z w n m u v a1 b1 a2 b2 k).elim

end Table
end EFL13M33Three.Outside.Regular.Leaf
