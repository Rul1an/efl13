module
public import EFL13.M33Three.ReciprocalTwoBatchLongNeededTen
public import EFL13.M33Three.ReciprocalTwoBatchLongVerifiedThree
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSheets
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveFromChecked
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.LastRows
open EFL13Completion OddThree.LongRows OddThree.LongRows.Joint Walk8 Mono39
set_option autoImplicit false
set_option Elab.async false

theorem oddFromThreeTables (l4 : Usable Walk8.lev4)
    (l5 : Usable Walk8.lev5 ∧ ThirdFull)
    (s4 : OddFour.Input) : Solves oddTail := by
  intro Q sz lin cov cap mem
  exact fromNeededSix (reuseTables verifiedThree) l4 l5
    OddThree.completeShort s4 OddFive.checkedRoots sz lin cov cap mem

end EFL13M33Three.QuadNine.Walk10.LastRows
