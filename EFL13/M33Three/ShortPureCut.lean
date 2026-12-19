module
public import EFL13.M33Three.MaximalShort
public import EFL13.M33Three.FiveExtend13
public import EFL13.M33Three.ShortStar5End
public import EFL13.M33Three.ShortStar6End
public import EFL13.M33Three.Pivot55End
@[expose] public section

namespace EFL13M33Three.Outside.ShortPure
open EFL13Geometry EFL13Completion EFLFan Regular Finset

def degrees : List (Nat × Nat) := [(5,4),(5,3),(4,4),(4,3),(3,3)]

def Remainder (Q : Family) : Prop :=
  (∀ x, 2 ≤ degree Q x) → (¬ ∃ c : Line → Fin 5, Valid (tri Q) c)

def Centres (Q : Family) : Prop :=
  ∃ a b, OrderedHubs Q a b ∧ (degree Q a,degree Q b) ∈ degrees ∧
    (∀ x, degree Q x ≤ degree Q a) ∧
    (∀ x y, OrderedHubs Q x y → degree Q x = degree Q a → degree Q y ≤ degree Q b) ∧
    ((tri Q) \ (starAt Q a ∪ starAt Q b)).card + degree Q a + degree Q b = count Q 3 + 1

theorem cut {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    Remainder Q ∧ Centres Q := by
  refine ⟨fun low c => no (five_suffices lin sz cap low c),?_⟩
  have top (p) : degree Q p ≤ 5 := by
    have := degree_le_six lin p
    by_contra! h
    rcases (show count Q 3 = 11 ∨ count Q 3 = 12 by omega) with e|e
    · exact no (Seven.Short5.colour lin e sz cap (a:=p) (by omega))
    exact no (Seven.Short6.colour lin e sz cap (a:=p) (by omega))
  obtain ⟨a,b,hub,best⟩ := maximal_link (linked_of_count lin 2 (.inl ⟨rfl,lo⟩)) top
  obtain ⟨_,_,_,_,_,_,_,_,_,num,_⟩ := linked_split_any lin hub
  refine ⟨a,b,hub,?_,largest_link lin lo top hub best,?_,num⟩
  · have no55 : degree Q a = 5 → degree Q b = 5 → False :=
      fun da db => no (BothSmall.colour lin (by omega) hi sz cap hub.1 da db hub.2.1)
    have smaller : degree Q b ≠ 5 := by
      intro eq
      have := top a
      have ord := hub.2.2.2
      exact no55 (by omega) eq
    have l := hub.2.2.1
    have h := hub.2.2.2
    have := top a
    simp only [degrees,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  · intro x y h e
    rcases best x y h with small|same
    · omega
    exact same.2

theorem suffice {Q : Family} (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (remaining : Remainder Q → Centres Q → Colorable Q) : Colorable Q := by
  by_contra no
  obtain ⟨r,c⟩ := cut lin lo hi sz cap no
  exact no (remaining r c)
end EFL13M33Three.Outside.ShortPure
