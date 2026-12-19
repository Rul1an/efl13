module
public import EFL13.M33Three.LeafDuoRows
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

open Sharp

/-- Two leaves and four points of triple degree two. Missing pairs are allowed. -/
theorem sixLow (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p) (six : Six (tri Q)) : Colorable Q := by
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
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  exact of_completion (complete (covers_completion Q) (linear_completion lin)
    (length_completion sz) high xy ((deg _).trans dx) ((deg _).trans dy) size
    (fun p hp => (deg p).trans (two p hp)) (fun p hp => (rest p hp).trans (deg p).ge)
    (by rw [same]; exact six))

def SingleCentre (Q : Family) :=
  count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q → loss Q ≤ 2 →
  (centres Q).card = 1 ∧ (weak Q).card = 3 ∧ Six (tri Q) ∧
  ∃ x y, x ≠ y ∧ degree Q x = 1 ∧ degree Q y = 1 ∧
    ∀ p, p ≠ x → p ≠ y → 2 ≤ degree Q p

theorem singleOnly (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (no : ¬ Colorable Q) : SingleCentre Q := by
  intro t top sep small
  have many : Pad.AtLeastTwo Q := by
    intro t' top' sep'
    by_contra! h
    exact no (Pad.oneSparse lin sz cap t' top' sep' (by omega))
  obtain ⟨six,x,y,xy,dx,dy,low,cases⟩ := boundary lin sz cap many no t top sep small
  rcases cases with ⟨one,three⟩|⟨_,four,_⟩
  · exact ⟨one,three,six,x,y,xy,dx,dy,low⟩
  exfalso
  apply no
  refine sixLow lin sz cap xy dx dy four (fun _ m => (mem_filter.mp m).2) ?_ six
  intro p h
  simp only [mem_insert,not_or] at h
  have := low p h.1 h.2.1
  have n : degree Q p ≠ 2 := fun e => h.2.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

theorem twoCentres (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (two : (centres Q).card = 2) (small : loss Q ≤ 2) : Colorable Q := by
  by_contra no
  have := (singleOnly lin sz cap no t top sep small).1
  omega

theorem reduceShort (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → LargeLoss Q → Pad.AtLeastTwo Q → SingleCentre Q → Colorable Q) :
    Colorable Q := by
  apply Pad.restrictShort lin sz cap lo hi
  intro o m many
  by_contra no
  exact no (rest o m many (singleOnly lin sz cap no))

end Duo
end EFL13M33Three.Outside.Regular.Leaf
