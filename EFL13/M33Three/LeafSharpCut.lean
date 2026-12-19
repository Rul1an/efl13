module
public import EFL13.M33Three.LeafSharpSix
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem separate (ha : degree Q p = 4) (hb : degree Q q = 3)
    (top : ∀ x, degree Q x ≤ degree Q p)
    (best : ∀ x y, OrderedHubs Q x y → degree Q x = degree Q p → degree Q y ≤ degree Q q) :
    apart Q := by
  intro T t x hx dx y hy ne
  by_contra! h
  have high := top y
  have hub : OrderedHubs Q x y :=
    ⟨ne.symm,⟨T,t,hx,hy⟩,by omega,by omega⟩
  have := best x y hub (by omega)
  omega

def Outstanding (Q : Family) :=
  AfterWalk Q ∧
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ Five.pendingHubs (count Q 3) ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1 ∧
    (count Q 3 = 11 → degree Q a = 4 → degree Q b = 3 →
      apart Q ∧ (centres Q).card ≤ 2 ∧ ∃ x, degree Q x ≤ 1)

theorem cut (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3) (no : ¬ Colorable Q) :
    Outstanding Q := by
  obtain ⟨after,a,b,hub,h,top,best,n⟩ := Five.cut lin lo hi sz cap no
  refine ⟨after,a,b,hub,h,top,best,n,?_⟩
  intro t ha hb
  have sep := separate ha hb top best
  refine ⟨sep,twoMax sep t,?_⟩
  by_contra! low
  exact no (fourThree lin sz cap t (fun x => (top x).trans ha.le) sep low)

theorem reduce (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (rest : Outstanding Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (rest (cut lin lo hi sz cap no))
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
