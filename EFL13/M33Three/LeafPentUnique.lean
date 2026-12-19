module
public import EFL13.M33Three.LeafPentCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def LastTwo (Q : Family) :=
  number Q 0 = 0 ∧ ((number Q 1 = 1 ∧ number Q 2 = 6 ∧ number Q 3 = 5) ∨
    (number Q 1 = 2 ∧ number Q 2 = 4 ∧ number Q 3 = 6))

theorem uniqueLeft (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (dx : degree Q x = 5) (low : ∀ p, p ≠ x → degree Q p ≤ 3)
    (no : ¬ Colorable Q) : LastTwo Q ∧ balanced Q := by
  have g : narrow Q x := fun _ _ _ _ ne => low _ ne
  have good := (balancedOrDone lin sz cap t dx g).resolve_right no
  have six := (equivalence lin t dx g).1.mpr good
  have top (p) : degree Q p ≤ 5 := by
    by_cases ne : p = x
    · exact ne.symm ▸ dx.le
    exact (low _ ne).trans (by decide)
  have n3 : ¬ Table.Three Q := fun m => no (Table.tripleLow lin sz cap t.le six m)
  have n4 : ¬ Table.OtherFour Q := fun m => no (Table.lowFour lin sz cap t.le six m)
  have nr : ¬ Table.TwoRows Q := fun m => no (Table.lowRows lin sz cap t.le six m)
  have noZ (z : number Q 0 = 1) (l : number Q 1 = 0) (w : number Q 2 = 5) (h : number Q 3 = 6) :
      False := no (onlyZero lin sz cap top t six z l w h)
  have noL (z : number Q 0 = 0) (l : number Q 1 = 0) (h : 3 ≤ number Q 3) : False := by
    apply no
    apply Walk.three_suffices lin sz cap _ (by omega) h six
    intro p
    have := noneOfCount z p
    have := noneOfCount l p
    omega
  have noA (z : number Q 0 = 0) (l : number Q 1 = 3) (w : number Q 2 = 2) : False := by
    apply no
    apply Table.byCountsSlim lin sz cap t.le six Table.Job.permit11122 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [z,l,w] <;> decide
  have noB (z : number Q 0 = 1) (l : number Q 1 = 1) (w : number Q 2 = 3) : False := by
    apply no
    apply Table.byCountsSlim lin sz cap t.le six Table.Job.permit01222 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [z,l,w] <;> decide
  obtain ⟨eq,tot⟩ := uniqueCount t dx low
  refine ⟨?_,good⟩
  unfold Table.Three at n3
  unfold Table.OtherFour at n4
  unfold Table.TwoRows at nr
  unfold LastTwo
  by_cases z : number Q 0 = 0
  · rcases (show number Q 1 = 0 ∨ number Q 1 = 1 ∨ number Q 1 = 2 ∨ number Q 1 = 3 ∨
        number Q 1 = 4 by omega) with e|e|e|e|e
    · exact (noL z e (by omega)).elim
    · exact ⟨z,.inl ⟨e,by omega,by omega⟩⟩
    · exact ⟨z,.inr ⟨e,by omega,by omega⟩⟩
    · exact (noA z e (by omega)).elim
    exact (n4 (.inl ⟨z,e,by omega⟩)).elim
  by_cases one : number Q 0 = 1
  · by_cases e : number Q 1 = 0
    · exact (noZ one e (by omega) (by omega)).elim
    by_cases k : number Q 1 = 1
    · exact (noB one k (by omega)).elim
    exact (n4 (.inr (.inr ⟨one,by omega,by omega⟩))).elim
  by_cases e : number Q 1 = 0
  · exact (nr (.inl ⟨by omega,e,by omega⟩)).elim
  exact (n3 (.inr (.inl ⟨by omega,by omega,by omega⟩))).elim

end Pent
end EFL13M33Three.Outside.Regular.Leaf
