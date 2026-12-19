module
public import EFL13.M33Three.LeafOneCover
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace One
open EFLF3 EFL13M33Three.Outside.ShortPure Five Duo Sharp
variable {x y z a b e p u v w : P} {J U V : Line}

theorem fiveLow (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (six : Six (tri Q))
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 3) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have cap' (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  have hm : high (completion Q) = high Q := by unfold high; simp only [deg]
  obtain ⟨a,b,e,ab,ae,be,rfl⟩ := card_eq_three.mp size
  have da := two a (by simp)
  have db := two b (by simp)
  have de := two e (by simp)
  have diff : distinctFive x y a b e := by unfold distinctFive; grind only
  exact of_completion (One.covered (linear_completion lin) (covers_completion Q) (length_completion sz)
    cap' (by rw [hm]; exact many) (by rw [same]; exact six) ((deg _).trans dx)
    ((deg _).trans dy) ((deg _).trans da) ((deg _).trans db) ((deg _).trans de)
    diff (fun p hp => (rest p hp).trans (deg p).ge))

theorem smallLoss (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q) (small : loss Q ≤ 2) :
    Colorable Q := by
  by_contra no
  obtain ⟨one,three,six,x,y,xy,dx,dy,low⟩ := singleOnly lin sz cap no t top sep small
  have many : 6 ≤ (high Q).card := by
    have := Pad.excess top t
    rw [one,lossTwo xy dx dy low] at this
    omega
  apply no
  refine fiveLow lin sz cap many six xy dx dy three (fun _ m => (mem_filter.mp m).2) ?_
  intro p h
  simp only [mem_insert,not_or] at h
  have := low p h.1 h.2.1
  have n : degree Q p ≠ 2 := fun e => h.2.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

def DeficitThree (Q : Family) :=
  count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q → 3 ≤ loss Q

theorem restrictShort (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → DeficitThree Q → Colorable Q) : Colorable Q := by
  apply Sharp.nextCut lin sz cap lo hi
  intro o _
  by_contra no
  apply no
  refine rest o ?_
  intro t top sep
  by_contra! h
  exact no (smallLoss lin sz cap t top sep (by omega))

end One
end EFL13M33Three.Outside.Regular.Leaf
