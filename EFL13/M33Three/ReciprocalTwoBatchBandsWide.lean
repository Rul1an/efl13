module
public import EFL13.M33Three.ReciprocalTwoBatchBands13
public import EFL13.M33Three.ReciprocalTwoBatchLongTriple
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.LastRows
open EFL13Completion OddThree.LongRows Walk8 Mono39
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

theorem longThree (tab : LongTables c3) {t : ℕ} (a : 11 ≤ t) (b : t ≤ 16) :
    AtCross t 3 := by
  intro F L S total n fail
  exact closeBy a b (fun r hr T ls tri _ => Or.inl (tab r hr T ls tri).2) S total n fail

theorem wideBand (three : LongTables c3) (four : LongTables Walk8.lev4)
    (five : LongTables Walk8.lev5) (corner : ThirdFull) (six : MaxBank 6 Walk8.lev6) :
    Solves (band 14 17) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  have ne : s ≠ 2 := by
    intro e
    have le : t ≤ 13 := (junctionBounds _ m).2.2.1 e
    omega
  rcases (show s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl
  · exact longThree three (by omega) ((junctionBounds _ m).2.2.2 rfl) S total n fail
  · exact atFourLong four (by omega) hi S total n fail
  · by_cases mid : t ≤ 16
    · exact atFiveLong five (by omega) mid S total n fail
    obtain rfl : t = 17 := by omega
    exact atSeventeen five (tripleLast corner) S total n fail
  exact sixAt hi six S total n fail

theorem middleBand (two : ∀ t, t ≤ 13 → AtCross t 2) (three : LongTables c3)
    (four : LongTables Walk8.lev4) (five : LongTables Walk8.lev5)
    (smallFour : OddFour.Input) (smallFive : OddFive.Input) (six : MaxBank 6 Walk8.lev6) :
    Solves (band 11 13) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t hi S total n fail
  · exact longThree three lo (by omega) S total n fail
  · by_cases q : t ≤ 11
    · exact OddFour.solve smallFour (by omega) q S total n fail
    exact atFourLong four (t:=t) (by omega) (by omega) S total n fail
  · by_cases q : t ≤ 12
    · exact OddFive.atFiveFull (OddFive.palette smallFive) (by omega) q S total n fail
    exact atFiveLong five (t:=t) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

end EFL13M33Three.QuadNine.Walk10.LastRows
