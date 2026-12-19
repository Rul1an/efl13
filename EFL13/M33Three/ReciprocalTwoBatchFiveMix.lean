module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeLong
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPalette
public import EFL13.M33Three.ReciprocalTwoBatchFiveSeven
public import EFL13.M33Three.ReciprocalTwoBatchLowJoined
public import EFL13.M33Three.ReciprocalTwoBatchStepSix27
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Completion Walk8 Mono39
open OddThree.LongRows
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure MixedInputs (extra : Extra7) : Prop where
  long : ∀ t0, 11 ≤ t0 → t0 ≤ 16 →
    ∀ t ∈ c3, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) → T.card = 3 →
      Table T ∨ Other t0 T
  fourSmall : OddFour.Input
  fourRest : ∀ t, 12 ≤ t → t ≤ 17 → AtCross t 4
  fiveWords : SevenPalette lev5 extra
  fiveCells : Supply7 lev5 extra 3
  fiveRest : ∀ t, 13 ≤ t → t ≤ 17 → AtCross t 5
  six : MaxBank 6 Step27.tail6

theorem MixedInputs.lift {extra : Extra7} (p : MixedInputs extra) : AboveSmall where
  long _ lo hi := closeBy lo hi (p.long _ lo hi)
  four t lo hi := by
    by_cases h : t ≤ 11
    · exact OddFour.solve p.fourSmall lo h
    exact p.fourRest t (by omega) hi
  five t lo hi := by
    by_cases h : t ≤ 12
    · exact atFiveSeven p.fiveWords p.fiveCells lo h
    exact p.fiveRest t (by omega) hi
  six := Step27.restore p.six

theorem combineMixed {extra : Extra7} (p : MixedInputs extra)
    (a : ∀ t, t ≤ 13 → AtCross t 2) (b : ∀ t, 8 ≤ t → t ≤ 10 → AtCross t 3) :
    ∀ v ∈ junctions, AtCross v.1 v.2 := reducedCross a b p.lift
end EFL13M33Three.QuadNine
