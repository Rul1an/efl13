module
public import EFL13.M33Three.ReciprocalTwoBatchBandsWide
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.LastRows
open EFL13Completion OddThree.LongRows Walk8 Mono39
set_option autoImplicit false
set_option maxHeartbeats 9600000

theorem sixBands :
    band 14 17 = band 17 17 ++ band 14 16 ∧
    band 11 13 = band 13 13 ++ band 12 12 ++ band 11 11 ∧
    band 17 17 = [(39,21,17,1,0)] ∧ band 14 16 = [(41,24,16,1,0),(43,27,15,1,0),(45,30,14,1,0)] ∧
    band 13 13 = [(47,33,13,1,0)] ∧ band 12 12 = [(49,36,12,1,0)] ∧
    band 11 11 = [(51,39,11,1,0)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mergeBands {a b : List Selective.Row} (l : Solves a) (r : Solves b) :
    Solves (a ++ b) := by
  intro Q sz lin cov cap mem
  rcases List.mem_append.mp mem with h|h
  · exact l sz lin cov cap h
  · exact r sz lin cov cap h

theorem allSixBands (a : Solves (band 17 17)) (b : Solves (band 14 16))
    (c : Solves (band 13 13)) (d : Solves (band 12 12)) (e : Solves (band 11 11))
    (f : Solves (band 8 10)) : Solves oddTail := by
  apply joinBands f
  · rw [sixBands.2.1]
    exact mergeBands (mergeBands c d) e
  · rw [sixBands.1]
    exact mergeBands a b

theorem own39 (four : LongTables Walk8.lev4)
    (five : LongTables Walk8.lev5)
    (corner : ThirdFull)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 17 17) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · have bad := (junctionBounds _ m).2.2.1 rfl
    omega
  · have bad := (junctionBounds _ m).2.2.2 rfl
    omega
  · exact atFourLong four (t:=t) (by omega) (by omega) S total n fail
  · obtain rfl : t = 17 := by omega
    exact atSeventeen five (tripleLast corner) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem own414345 (three : LongTables c3)
    (four : LongTables Walk8.lev4)
    (five : LongTables Walk8.lev5)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 14 16) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · have bad := (junctionBounds _ m).2.2.1 rfl
    omega
  · exact longThree three (by omega) (by omega) S total n fail
  · exact atFourLong four (t:=t) (by omega) (by omega) S total n fail
  · exact atFiveLong five (t:=t) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem own47 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : LongTables c3)
    (four : LongTables Walk8.lev4)
    (five : LongTables Walk8.lev5)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 13 13) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact longThree three (by omega) (by omega) S total n fail
  · exact atFourLong four (t:=t) (by omega) (by omega) S total n fail
  · exact atFiveLong five (t:=t) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem own49 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : LongTables c3)
    (four : LongTables Walk8.lev4)
    (five : OddFive.Input)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 12 12) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact longThree three (by omega) (by omega) S total n fail
  · exact atFourLong four (t:=t) (by omega) (by omega) S total n fail
  · exact OddFive.atFiveFull (OddFive.palette five) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem own51 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : LongTables c3)
    (four : OddFour.Input)
    (five : OddFive.Input)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 11 11) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact longThree three (by omega) (by omega) S total n fail
  · exact OddFour.solve four (by omega) (by omega) S total n fail
  · exact OddFive.atFiveFull (OddFive.palette five) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

end EFL13M33Three.QuadNine.Walk10.LastRows
