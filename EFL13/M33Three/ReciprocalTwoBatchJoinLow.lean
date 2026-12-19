module
public import EFL13.M33Three.ReciprocalTwoBatchCaseRoute
public import EFL13.M33Three.ReciprocalTwoBatchTreeSupply
public import EFL13.M33Three.ReciprocalTwoBatchOddExcept
@[expose] public section

namespace EFL13M33Three.QuadNine
open EFL13Completion Walk8 Mono39 OddTwo.Small.Range
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4200000

structure OddInputs : Prop where
  first : OddTwo.Cover 6
  head2 : FirstRows 2 heads2
  head3 : FirstRows 3 heads3
  head4 : FirstRows 4 heads4
  short : SevenPalette c3 OddThree.ready
  long : ∀ t, 11 ≤ t → t ≤ 16 → AtCross t 3
  four : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 4
  five : ∀ t, 8 ≤ t → t ≤ 17 → AtCross t 5
  six : MaxBank 6 left25

theorem OddInputs.cross (h : OddInputs) : ∀ v ∈ junctions, AtCross v.1 v.2 := by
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
    exact twoRoute h.first (byHeads h.head2 h.head3 h.head4) S n (colliding fail) (by omega)
  · have bound : t ≤ 16 := (junctionBounds _ m).2.2.2 rfl
    by_cases q : t ≤ 10
    · exact S.viaDirect total n (retainCross (stage3 S) n (colliding fail))
        (OddThree.lowThree h.short lo q)
    exact h.long t (by omega) bound S total n fail
  · exact h.four t lo hi S total n fail
  · exact h.five t lo hi S total n fail
  exact S.viaOddMax (by omega) n (stage6 S) (remainingSix h.six)

end EFL13M33Three.QuadNine

namespace Erdos19.ViaFirstOdd
open EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.QuadNine
open EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 6000000

theorem solveListLow (five : QuadNine.CoversRemaining)
    (fortyFour : Last44) (panels : SixSwapPanels) (odd : OddInputs)
    {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (mem : stat Q ∈ Selective.otherRows) : Colorable Q := by
  rw [Erdos19.ViaFirstOdd.split.1,List.mem_cons] at mem
  rcases mem with m|m
  · exact at37 QuadNine.sixMassReady five sz lin cov cap m
  exact after37 fortyFour panels odd.cross sz lin cov cap m

end Erdos19.ViaFirstOdd
