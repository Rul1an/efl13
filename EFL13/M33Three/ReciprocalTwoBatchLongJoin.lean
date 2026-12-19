module
public import EFL13.M33Three.ReciprocalTwoBatchLongWide
public import EFL13.M33Three.ReciprocalTwoBatchFiveMix
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Completion Walk8 Mono39
open OddThree.LongRows
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure LongInputs (extra : Extra7) : Prop where
  three : LongTables c3
  fourSmall : OddFour.Input
  four : LongTables lev4
  fiveWords : SevenPalette lev5 extra
  fiveCells : Supply7 lev5 extra 3
  five : LongTables lev5
  last : AtCross 17 5
  six : MaxBank 6 Step27.tail6

theorem LongInputs.mixed {extra : Extra7} (p : LongInputs extra) : MixedInputs extra where
  long _ _ _ t ht T ls tri _ := Or.inl (p.three t ht T ls tri).2
  fourSmall := p.fourSmall
  fourRest _ := atFourLong p.four
  fiveWords := p.fiveWords
  fiveCells := p.fiveCells
  fiveRest t a b := by
    by_cases h : t ≤ 16
    · exact atFiveLong p.five a h
    obtain rfl : t = 17 := by omega
    exact p.last
  six := p.six

theorem uniformLong {extra : Extra7} (p : LongInputs extra)
    (a : ∀ t, t ≤ 13 → AtCross t 2) (b : ∀ t, 8 ≤ t → t ≤ 10 → AtCross t 3) :
    ∀ v ∈ junctions, AtCross v.1 v.2 := combineMixed p.mixed a b
end EFL13M33Three.QuadNine
