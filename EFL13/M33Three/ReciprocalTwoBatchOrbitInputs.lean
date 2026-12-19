module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeTransport
public import EFL13.M33Three.ReciprocalTwoBatchOddAllTwo
public import EFL13.M33Three.ReciprocalTwoBatchOddFourRoute
@[expose] public section

namespace EFL13M33Three.QuadNine
open EFL13Completion Walk8 Mono39 OddTwo.Small.Range
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure OrbitInputs (judge : Bet → Word → Prop) : Prop where
  first : OddTwo.Cover 6
  head3 : FirstRows 3 OddTwo.Small.heads3
  enough : FourRoute.Sound judge
  head4 : ∀ a ∈ OddTwo.Small.heads4, FourRoute.Tables judge a
  short : OddThree.Input
  long : ∀ t, 11 ≤ t → t ≤ 16 → AtCross t 3
  four : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 4
  five : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 5
  six : MaxBank 6 left25

theorem OrbitInputs.cross {judge : Bet → Word → Prop} (h : OrbitInputs judge) : ∀ v ∈ junctions, AtCross v.1 v.2 := by
  rintro ⟨t,s⟩ m F L S total n fail
  change count F 3 = t at total
  change (outer F L).card = s at n
  have limits : ∀ v ∈ junctions, 8 ≤ v.1 ∧ v.1 ≤ 17 := by decide +kernel
  have lo : 8 ≤ t := (limits _ m).1
  have hi : t ≤ 17 := (limits _ m).2
  have small : 2 ≤ s := (junctionBounds _ m).1
  have large : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · have bound : t ≤ 13 := (junctionBounds _ m).2.2.1 rfl
    exact twoRoute h.first (byHeads allTwo h.head3 (FourRoute.allFour h.enough h.head4)) S n (colliding fail) (by omega)
  · have bound : t ≤ 16 := (junctionBounds _ m).2.2.2 rfl
    by_cases q : t ≤ 10
    · exact S.viaDirect total n (retainCross (stage3 S) n (colliding fail))
        (OddThree.lowOfInput h.short lo q)
    exact h.long t (by omega) bound S total n fail
  · exact h.four t lo hi S total n fail
  · exact h.five t lo hi S total n fail
  exact S.viaOddMax (by omega) n (stage6 S) (remainingSix h.six)

end EFL13M33Three.QuadNine
