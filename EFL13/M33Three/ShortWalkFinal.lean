module
public import EFL13.M33Three.ShortWalkTwelve
public import EFL13.M33Three.ShortWalkCut
@[expose] public section
namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion EFLFan Regular Finset

def hubTypes (t : Nat) : List (Nat × Nat) :=
  if t = 11 then [(5,3),(4,4),(4,3),(3,3)] else [(5,4),(5,3),(4,4),(4,3)]

def Remaining (Q : Family) :=
  AfterWalk Q ∧
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ hubTypes (count Q 3) ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1 ∧
    (degree Q a = 3 → count Q 3 = 11 ∧ Six (tri Q) ∧ ∃ x, degree Q x ≤ 1)

theorem finalCut {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    Remaining Q := by
  have after := cutWalk lin lo hi sz cap no
  obtain ⟨a,b,hub,h,maxi,best,num⟩ := after.1.2
  have when3 (da : degree Q a = 3) : count Q 3 = 11 ∧ Six (tri Q) ∧ ∃ x, degree Q x ≤ 1 := by
    have top (p) : degree Q p ≤ 3 := (maxi p).trans da.le
    have lt : count Q 3 < 12 :=
      lt_of_not_ge (fun ge => no (Walk.twelve_through_thirteen lin sz cap top ge))
    exact ⟨by omega,(Walk.six_or_colour lin sz cap top lo hi).resolve_left no⟩
  refine ⟨after,a,b,hub,?_,maxi,best,num,when3⟩
  by_cases eq : count Q 3 = 11
  · simpa only [hubTypes,casesFor,eq,ite_true] using h
  simp only [hubTypes,casesFor,degrees,ite_eq_right eq,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with j|j|j|j|j
  · exact .inl j
  · exact .inr (.inl j)
  · exact .inr (.inr (.inl j))
  · exact .inr (.inr (.inr j))
  exact (eq (when3 (Prod.mk.inj j).1).1).elim

theorem finish {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (rest : Remaining Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (rest (finalCut lin lo hi sz cap no))

end EFL13M33Three.Outside.ShortPure
