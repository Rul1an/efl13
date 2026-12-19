module
public import EFL13.M33Three.ReciprocalTwoBatchOrbitInputs
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Completion Walk8 Mono39 OddTwo.Small.Range
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem reachTwo (first : OddTwo.Cover 6) (h3 : FirstRows 3 OddTwo.Small.heads3)
    (h4 : FirstRows 4 OddTwo.Small.heads4) {t : ℕ} (hi : t ≤ 13) :
    AtCross t 2 := by
  intro F L S total n fail
  change count F 3 = t at total
  exact twoRoute first (byHeads allTwo h3 h4) S n (colliding fail) (by omega)

theorem reachThree (short : OddThree.Input) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 10) :
    AtCross t 3 := by
  intro F L S total n fail
  exact S.viaDirect total n (retainCross (stage3 S) n (colliding fail))
    (OddThree.lowOfInput short lo hi)

structure AboveSmall : Prop where
  long : ∀ t, 11 ≤ t → t ≤ 16 → AtCross t 3
  four : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 4
  five : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 5
  six : MaxBank 6 left25

theorem reducedCross (a : ∀ t, t ≤ 13 → AtCross t 2)
    (b : ∀ t, 8 ≤ t → t ≤ 10 → AtCross t 3) (h : AboveSmall) :
    ∀ v ∈ junctions, AtCross v.1 v.2 := by
  rintro ⟨t,s⟩ m F L S total n fail
  change count F 3 = t at total
  change (outer F L).card = s at n
  have limits : ∀ v ∈ junctions, 8 ≤ v.1 ∧ v.1 ≤ 17 := by decide +kernel
  have lo : 8 ≤ t := (limits _ m).1
  have hi : t ≤ 17 := (limits _ m).2
  have small : 2 ≤ s := (junctionBounds _ m).1
  have large : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact a t ((junctionBounds _ m).2.2.1 rfl) S total n fail
  · by_cases q : t ≤ 10
    · exact b t lo q S total n fail
    exact h.long t (by omega) ((junctionBounds _ m).2.2.2 rfl) S total n fail
  · exact h.four t lo hi S total n fail
  · exact h.five t lo hi S total n fail
  exact S.viaOddMax (by omega) n (stage6 S) (remainingSix h.six)

end EFL13M33Three.QuadNine
