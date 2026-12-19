module
public import EFL13.M33Three.Cross54Set0
public import EFL13.M33Three.Cross54Set1
public import EFL13.M33Three.Cross54Set2
public import EFL13.M33Three.Cross54Set3
public import EFL13.M33Three.Cross54Set4
public import EFL13.M33Three.Cross54Set5
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
theorem support54 : EFL13M33Three.Cross.Norm.RectCatalog := by
  intro t h
  obtain ⟨b,h,k⟩ := List.mem_flatten.mp h
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_0 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_1 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_2 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_3 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_4 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact block54_5 _ k
  simp at h
end EFL13M33Three.Cross.Grid.Frame

namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family}
theorem threeLeft (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (t : count Q 3 = 12) (no : ¬ Colorable Q) :
    ∃ x y, OrderedHubs Q x y ∧
      (degree Q x,degree Q y) ∈ ([(5,3),(4,4),(4,3)] : List (Nat × Nat)) ∧
      (∀ v, degree Q v ≤ degree Q x) ∧
      (∀ u v, OrderedHubs Q u v → degree Q u = degree Q x → degree Q v ≤ degree Q y) ∧
      (rest Q x y).card + degree Q x + degree Q y = 13 :=
  twelve Frame.support54 lin lo hi t no
end EFL13M33Three.Cross.Norm
