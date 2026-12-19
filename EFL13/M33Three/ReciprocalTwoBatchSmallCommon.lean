module
public import EFL13.M33Three.ReciprocalTwoBatchLongSolve
public import EFL13.M33Three.ReciprocalTwoBatchPeak16
public import EFL13.M33Three.ReciprocalTwoBatchWideStage2224
public import EFL13.M33Three.ReciprocalTwoBatchWideStage3224
public import EFL13.M33Three.ReciprocalTwoBatchWideStage4224
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem sharedHigh (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (lo : 15 ≤ count Q 3) (hi : count Q 3 ≤ 17)
    (ex : count Q 3 = 15 → degree Q a = 6 → degree Q b = 6)
    (high : 5 ≤ degree Q c) : Colorable Q := by
  obtain ⟨cb,ba⟩ := h.sorted
  have top := h.cap
  have tall := h.tally
  by_cases small : (Outside.away Q T).card ≤ 1
  · exact closeLong q cap h (by omega) (by omega) high small
  have d : degree Q c = 5 := by omega
  rcases (show (Outside.away Q T).card = 2 ∨ (Outside.away Q T).card = 3 ∨
      (Outside.away Q T).card = 4 by omega) with u|u|u
  · exact solveTwin stage2 layerWide2224 q cap h u d
  · exact solveTwin stage3 layerWide3224 q cap h u d
  exact solveTwin stage4 layerWide4224 q cap h u d

theorem badCentreShared (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (lo : 15 ≤ count Q 3) (hi : count Q 3 ≤ 16) (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a ≤ 4 → ∀ p, degree Q p ≤ 4) ∧
      (5 ≤ degree Q c → count Q 3 = 15 ∧ degree Q a = 6 ∧ degree Q b = 5 ∧
        degree Q c = 5 ∧ (Outside.away Q T).card = 1) := by
  have pick : ∃ T a b c, Centre60 Q T a b c ∧ (degree Q a ≤ 4 → ∀ p, degree Q p ≤ 4) := by
    by_cases peak : ∃ p, 5 ≤ degree Q p
    · have h : ∃ T a b c, Centre60 Q T a b c ∧ 5 ≤ degree Q a := by
        rcases (show count Q 3 = 15 ∨ count Q 3 = 16 by omega) with t|t
        · exact peakFifteen q.linear t peak
        exact peakSixteen q.linear t peak
      obtain ⟨T,a,b,c,h,ha⟩ := h
      exact ⟨T,a,b,c,h,by omega⟩
    obtain ⟨T,a,b,c,h⟩ := choose60 q.linear (by omega)
    exact ⟨T,a,b,c,h,fun _ p => by have : ¬ 5 ≤ degree Q p := fun d => peak ⟨p,d⟩; omega⟩
  obtain ⟨T,a,b,c,h,hh⟩ := pick
  refine ⟨T,a,b,c,h,hh,?_⟩
  intro high
  have ne : ¬ (count Q 3 = 15 → degree Q a = 6 → degree Q b = 6) :=
    fun e => bad (sharedHigh q cap h lo (by omega) e high)
  obtain ⟨cb,ba⟩ := h.sorted
  have tall := h.tally
  omega
end EFL13M33Three.QuadNine.Walk10
