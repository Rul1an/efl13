module
public import EFL13.M33Three.LeafTableJobCoverX
public import EFL13.M33Three.LeafTableJobCoverY
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

open DoubleStar Sharp

def OtherFour (Q : Family) :=
  (number Q 0 = 0 ∧ number Q 1 = 4 ∧ number Q 2 = 0) ∨
  (number Q 0 = 0 ∧ number Q 1 = 3 ∧ number Q 2 = 1) ∨
  (number Q 0 = 1 ∧ number Q 1 = 2 ∧ number Q 2 = 1)

theorem lowFour (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) (rows : OtherFour Q) : Colorable Q := by
  rcases rows with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · apply byCounts lin sz cap t six allow1111 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide
  · apply byCounts lin sz cap t six Job.allow1112 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide
  · apply byCounts lin sz cap t six Job.allow0112 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide

def RestPair (Q : Family) := Census Q 0 3 2 6 2 ∨ Census Q 1 1 3 6 2

theorem pairLeft (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (no : ¬ Colorable Q) : RestPair Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F := by
  obtain ⟨h,six,f⟩ := half lin sz cap t top sep no
  have n : ¬ OtherFour Q := fun u => no (lowFour lin sz cap t.le six u)
  refine ⟨?_,six,f⟩
  rcases h with a|b|c|d|e
  · exact (n (.inr (.inl ⟨a.1,a.2.1,a.2.2.1⟩))).elim
  · exact .inl b
  · exact (n (.inl ⟨c.1,c.2.1,c.2.2.1⟩)).elim
  · exact .inr d
  · exact (n (.inr (.inr ⟨e.1,e.2.1,e.2.2.1⟩))).elim

theorem fewLow (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (few : number Q 0 + number Q 1 + number Q 2 ≠ 5) : Colorable Q := by
  by_contra no
  rcases (pairLeft lin sz cap t top sep no).1 with ⟨x,y,z,_⟩|⟨x,y,z,_⟩ <;> omega

theorem oneCentre (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4)
    (few : number Q 4 ≤ 1) : Colorable Q := by
  have sep : apart Q := by
    intro U _ x _ dx y _ ne
    have dy := top y
    by_contra! h
    have le : ({x,y} : Line) ⊆ univ.filter (fun z => degree Q z = 4) := by
      intro i m
      simp only [mem_insert,mem_singleton] at m
      exact mem_filter.mpr ⟨mem_univ _,by rcases m with rfl|rfl <;> omega⟩
    have lim := (card_le_card le).trans few
    rw [card_eq_two.mpr ⟨x,y,ne.symm,rfl⟩] at lim
    omega
  by_contra no
  rcases (pairLeft lin sz cap t top sep no).1 with ⟨_,_,_,_,k⟩|⟨_,_,_,_,k⟩ <;> omega

def PendingPair (Q : Family) := count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q →
  RestPair Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F

theorem reducePair (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → PendingPair Q → Colorable Q) : Colorable Q := by
  apply Sharp.reduce lin lo hi sz cap
  intro o
  by_contra no
  exact no (rest o (fun t top sep => pairLeft lin sz cap t top sep no))

end Table
end EFL13M33Three.Outside.Regular.Leaf
