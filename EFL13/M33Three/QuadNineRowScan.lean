module
public import EFL13.M33Three.QuadNineRowFamily
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def scanMoves {α : Type} (f : Rep → α → Bool) : List Rep → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && scanMoves f as bs
  | _, _ => false

theorem readScan {α : Type} {f : Rep → α → Bool} {as : List Rep} {bs : List α}
    (h : scanMoves f as bs = true) {a : Rep} (ha : a ∈ as) : ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [scanMoves] at h
    | cons y ys =>
      rw [scanMoves,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|m
      · exact ⟨y,h.1⟩
      · exact ih h.2 m

def locations (d : ℕ) (t : PairState) :=
  EFLSlots.matches d (EFLOuter.gen (t.1 ++ t.2) 9 2 511)
def Eligible (d : ℕ) (t : PairState) (s : Rep) :=
  d = 1 ∨ support (base t.1) ≠ support (base t.2) ∨ support (base t.1) ≠ support (base s)
def SectionOK (d : ℕ) (t : PairState) :=
  ∀ s ∈ locations d t, Eligible d t s → Solved (5-d) (t.1,t.2,s)

theorem finishSections {d : ℕ} (h : ∀ t ∈ ShortBase.ends, SectionOK d t) : Need d := by
  intro t m s member A row size off eligible
  exact h t m s member eligible A row size off

def skipClique (d : ℕ) (t : PairState) (s : Rep) :=
  d == 2 && t == ([3,12],[5,10]) && s == [6,9]

theorem skipImpossible {d : ℕ} {t : PairState} {s : Rep}
    (m : skipClique d t s = true) : ¬Eligible d t s := by
  simp only [skipClique,Bool.and_eq_true,beq_iff_eq] at m
  rcases m with ⟨⟨rfl,rfl⟩,rfl⟩
  have ab : support (base [3,12]) = support (base [5,10]) := by decide +kernel
  have ac : support (base [3,12]) = support (base [6,9]) := by decide +kernel
  simp [Eligible,← ab,← ac]

end EFL13M33Three.QuadNine.NineRows
