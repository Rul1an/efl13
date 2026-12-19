module
public import EFL13.M33Three.LeafTableP017
public import EFL13.M33Three.LeafTableP027
public import EFL13.M33Three.LeafTableP113
public import EFL13.M33Three.LeafTableP117
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem rowEq {α : Type} (f : I3 → α) {x y z : α} (e : f 0 = x) (g : f 1 = y)
    (h : f 2 = z) : f = row x y z := by
  funext a
  rcases index3 a with rfl|rfl|rfl
  · exact e
  · exact g
  · exact h

theorem noBan {G : I3 → I3 → Prop} {F : I3 → Finset C} (h : Local G F)
    (x : F 0 = ∅) (y : F 1 = ∅) : G = graph true := by
  apply clear h x
  refine ⟨fun _ => rfl,fun _ => ?_⟩
  by_contra n
  obtain ⟨i,u,_⟩ := h.share 1 2 (by decide) n
  rw [y] at u
  exact notMem_empty _ u

theorem allow001 : Allows (row 0 0 1) := by
  intro G F h size
  have x := card_eq_zero.mp (show (F 0).card = 0 from size 0)
  have y := card_eq_zero.mp (show (F 1).card = 0 from size 1)
  obtain ⟨j,z⟩ := card_eq_one.mp (show (F 2).card = 1 from size 2)
  rw [noBan h x y]
  rw [rowEq F x y z] at size ⊢
  exact k017ready j size

theorem allow002 : Allows (row 0 0 2) := by
  intro G F h size
  have x := card_eq_zero.mp (show (F 0).card = 0 from size 0)
  have y := card_eq_zero.mp (show (F 1).card = 0 from size 1)
  obtain ⟨i,j,_,z⟩ := card_eq_two.mp (show (F 2).card = 2 from size 2)
  rw [noBan h x y]
  rw [rowEq F x y z] at size ⊢
  exact k027ready i j size

theorem allow011 : Allows (row 0 1 1) := by
  intro G F h size
  have x := card_eq_zero.mp (show (F 0).card = 0 from size 0)
  obtain ⟨i,y⟩ := card_eq_one.mp (show (F 1).card = 1 from size 1)
  obtain ⟨j,z⟩ := card_eq_one.mp (show (F 2).card = 1 from size 2)
  by_cases e : G 1 2
  · rw [clear h x true (by simp [e])]
    rw [rowEq F x y z] at size ⊢
    exact k117ready i j size
  obtain ⟨u,m,n⟩ := h.share 1 2 (by decide) e
  rw [y,mem_singleton] at m
  rw [z,mem_singleton] at n
  rw [m.symm.trans n] at y
  rw [clear h x false (by simp [e])]
  rw [rowEq F x y z] at size ⊢
  exact k113ready j size

end Table
end EFL13M33Three.Outside.Regular.Leaf
