module
public import EFL13.M33Three.LeafFiveDone
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
open EFL13M33Three.Outside.ShortPure

def pendingHubs (t : Nat) : List (Nat × Nat) :=
  if t = 11 then [(5,3),(4,4),(4,3)] else [(5,4),(5,3),(4,4),(4,3)]

def Still (Q : Family) :=
  AfterWalk Q ∧
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ pendingHubs (count Q 3) ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1

theorem cut (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3) (no : ¬ Colorable Q) :
    Still Q := by
  obtain ⟨after,a,b,hub,h,top,best,n,_⟩ := finalCut lin lo hi sz cap no
  refine ⟨after,a,b,hub,?_,top,best,n⟩
  have large : 3 < degree Q a := lt_of_not_ge (fun e =>
    no (degreeThree lin sz cap lo (fun x => (top x).trans e)))
  by_cases t : count Q 3 = 11
  · simp only [hubTypes,pendingHubs,t,ite_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
    grind
  simpa only [hubTypes,pendingHubs,ite_eq_right t] using h

theorem reduce (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (rest : Still Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (rest (cut lin lo hi sz cap no))
end Five
end EFL13M33Three.Outside.Regular.Leaf
