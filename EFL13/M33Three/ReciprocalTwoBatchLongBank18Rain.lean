module
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart0
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart1
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart2
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart3
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart4
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainPart5
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Rain
open Pilot18.Bridge
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option Elab.async false
theorem bank : RangeOK 0 792 :=
  (combine (combine (combine (combine block0 (combine block1 block2)) (combine (combine block3 block4) (combine block5 block6))) (combine (combine (combine block7 block8) (combine block9 block10)) (combine (combine block11 block12) (combine block13 block14)))) (combine (combine (combine block15 (combine block16 block17)) (combine (combine block18 block19) (combine block20 block21))) (combine (combine (combine block22 block23) (combine block24 block25)) (combine (combine block26 block27) (combine block28 block29)))))

theorem testAll (k : ℕ) : testKey k = true := by
  by_cases on : live k = true
  · exact bank k (Nat.zero_le _) (liveBound on)
  simp [testKey,on]

theorem liveUsable {k : ℕ} (h : live k = true) : Words.usable k = true := by
  have t := testAll k
  simp only [testKey,h,Bool.not_true,Bool.false_or,Bool.and_eq_true] at t
  exact t.1

theorem fitLong {k i : ℕ} (hi : i < wide.length) (h : (b k).testBit i = true) :
    ok k (base wide[i]) := by
  rw [b,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  apply discharge wideEntered hi (by rw [wideSize] at hi;omega) (testAll k)
  simpa only [Nat.zero_add] using h.2

theorem fitShort {k i : ℕ} (hi : i < thirds.length) (h : (s k)[i]? = some true) :
    ok k (base thirds[i]) := by
  have lt : i < 170 := by rwa [thirdsSize] at hi
  have lim : i < (s k).length := by rwa [lengthS]
  rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
  apply discharge thirdsEntered hi (by omega) (testAll k)
  simpa only [s,List.getElem_map,List.getElem_range] using h

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Rain
