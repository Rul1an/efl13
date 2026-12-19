module
public import EFL13.M33Three.ReciprocalTwoBatchRemainder13
public import EFL13.M33Three.ReciprocalTwoBatchLowJoined
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchJoinLow
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.LastRows
open Finset EFL13Geometry EFL13Completion Outside Walk8 Mono39
open EFL13M33Three.Vacancy (outer)
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

def band (a b : ℕ) := oddTail.filter fun v => decide (a ≤ v.2.2.1 ∧ v.2.2.1 ≤ b)

theorem splitBands :
    band 8 10 = [(53,42,10,1,0),(55,45,9,1,0),(57,48,8,1,0)] ∧
    band 11 13 = [(47,33,13,1,0),(49,36,12,1,0),(51,39,11,1,0)] ∧
    band 14 17 = [(39,21,17,1,0),(41,24,16,1,0),(43,27,15,1,0),(45,30,14,1,0)] ∧
    oddTail = band 14 17 ++ band 11 13 ++ band 8 10 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem joinBands (a : Solves (band 8 10)) (b : Solves (band 11 13))
    (c : Solves (band 14 17)) : Solves oddTail := by
  intro Q sz lin cov cap mem
  rw [splitBands.2.2.2, List.mem_append, List.mem_append] at mem
  rcases mem with (h|h)|h
  · exact c sz lin cov cap h
  · exact b sz lin cov cap h
  · exact a sz lin cov cap h

theorem fromBand {a b : ℕ} (resolver : ∀ t s, (t,s) ∈ junctions → a ≤ t → t ≤ b → AtCross t s) :
    Solves (band a b) := by
  intro Q sz lin cov cap v
  obtain ⟨m, hm⟩ := List.mem_filter.mp v
  have limits : a ≤ count Q 3 ∧ count Q 3 ≤ b := of_decide_eq_true hm
  have key := of_decide_eq_true (List.all_eq_true.mp exactOddTail.2.2.2 _ m)
  change 8 ≤ count Q 3 ∧ count Q 3 ≤ 17 ∧ count Q 4 = 1 ∧ count Q 5 = 0 at key
  have one : (Q.filter (fun L => L.card = 4)).card = 1 := key.2.2.1
  obtain ⟨L,u⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 4)).card by omega)
  obtain ⟨l,h⟩ := mem_filter.mp u
  have rest : ∀ M ∈ Q, M ≠ L → M.card ≤ 3 := by
    intro M j ne
    have := cap M j
    by_contra! big
    by_cases four : M.card = 4
    · exact ne (card_le_one.mp one.le M (mem_filter.mpr ⟨j,four⟩) L u)
    have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨j,by omega⟩⟩
    omega
  have S : Quad Q L := ⟨⟨sz,lin,cov⟩,l,h,rest,key.1⟩
  by_contra fail
  obtain ⟨meet,mem⟩ := reduced_cross S key.2.1 fail
  exact fail (resolver _ _ mem limits.1 limits.2 S rfl rfl meet)

theorem sixAt {t : ℕ} (hi : t ≤ 17) (bank : MaxBank 6 Walk8.lev6) : AtCross t 6 := by
  intro F L S total n _
  change count F 3 = t at total
  exact S.viaOddMax (by omega) n (Walk8.stage6 S) bank

theorem shortBand (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : ∀ t, 8 ≤ t → t ≤ 10 → AtCross t 3)
    (four : OddFour.Input) (five : OddFive.Input) (six : MaxBank 6 Walk8.lev6) :
    Solves (band 8 10) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact three t lo hi S total n fail
  · exact OddFour.solve four lo (by omega) S total n fail
  · exact OddFive.atFiveFull (OddFive.palette five) lo (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

end EFL13M33Three.QuadNine.Walk10.LastRows
