module
public import EFL13.M33Three.ShortPureCut
public import EFL13.M33Three.Pivot54End
@[expose] public section
namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion EFLFan Regular Finset

def casesFor (t : Nat) : List (Nat × Nat) :=
  if t = 11 then [(5,3),(4,4),(4,3),(3,3)] else degrees

def OpenCase (Q : Family) :=
  Remainder Q ∧
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ casesFor (count Q 3) ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1

theorem restrict {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    OpenCase Q := by
  obtain ⟨r,a,b,hub,h,maxi,best,num⟩ := cut lin lo hi sz cap no
  refine ⟨r,a,b,hub,?_,maxi,best,num⟩
  unfold casesFor
  split
  · rcases List.mem_cons.mp h with e|tail
    · obtain ⟨da,db⟩ := Prod.mk.inj e
      exact (no (Short54.colour lin (by omega) (by omega) sz cap hub.1 da db hub.2.1)).elim
    exact tail
  exact h

theorem reduce {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (remaining : OpenCase Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (remaining (restrict lin lo hi sz cap no))
end EFL13M33Three.Outside.ShortPure
