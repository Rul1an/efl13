module
public import EFL13.M33Three.LeafTableOneLeft
public import EFL13.M33Three.LeafTableJobCoverLast
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

open Sharp

theorem separatedEleven (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q) : Colorable Q := by
  by_contra no
  obtain ⟨⟨x,y,z,_⟩,six,_⟩ := oneLeft lin sz cap t top sep no
  apply no
  apply byCountsSlim lin sz cap t.le six Job.permit11122 (by decide)
  intro d h
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide

def lastHubs (t : ℕ) : List (ℕ × ℕ) :=
  if t = 11 then [(5,3),(4,4)] else [(5,4),(5,3),(4,4),(4,3)]

def Remainder (Q : Family) :=
  AfterWalk Q ∧
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ lastHubs (count Q 3) ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1

theorem remainder (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12) (no : ¬ Colorable Q) : Remainder Q := by
  obtain ⟨after,a,b,hub,h,top,best,n,j⟩ := Sharp.cut lin lo hi sz cap no
  refine ⟨after,a,b,hub,?_,top,best,n⟩
  by_cases t : count Q 3 = 11
  · simp [Five.pendingHubs,t] at h
    rcases h with p|p|⟨u,v⟩
    · simp [lastHubs,t,p]
    · simp [lastHubs,t,p]
    exact (no (separatedEleven lin sz cap t (fun x => (top x).trans u.le) (j t u v).1)).elim
  simpa [Five.pendingHubs,lastHubs,t] using h

theorem reduceRest (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12) (rest : Remainder Q → Colorable Q) :
    Colorable Q := by
  by_contra no
  exact no (rest (remainder lin sz cap lo hi no))

end Table
end EFL13M33Three.Outside.Regular.Leaf
