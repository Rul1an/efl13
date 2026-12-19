module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneCases
public import EFL13.M33Three.ReciprocalTwoBatchShared4Low
public import EFL13.M33Three.ReciprocalTwoBatchShared4Wide
public import EFL13.M33Three.ReciprocalTwoBatchShared4High
public import EFL13.M33Three.ReciprocalTwoBatchShared4Last
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared4
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem provedLow : FourRoute.Table fits head [1, 2, 3] [0, 1, 2] [0, 1, 2] :=
  readTable (a:=head) (V:=votes) headGood (joinCodes (joinCodes (readOne list1) (readOne list2)) (readOne list3)) (joinCodes (joinCodes (readOne list0) (readOne list1)) (readOne list2)) (joinCodes (joinCodes (readOne list0) (readOne list1)) (readOne list2)) (simSquare runLow)

theorem provedWide : FourRoute.Table fits head [3] [3] [0, 1] :=
  readTable (a:=head) (V:=votes) headGood (readOne list3) (readOne list3) (joinCodes (readOne list0) (readOne list1)) (simRotate (simSquare runWide))

theorem provedHigh : FourRoute.Table fits head [4] [0, 1, 2] [0, 1] :=
  readTable (a:=head) (V:=votes) headGood (readOne list4) (joinCodes (joinCodes (readOne list0) (readOne list1)) (readOne list2)) (joinCodes (readOne list0) (readOne list1)) (simBox runHigh)

theorem provedLast : FourRoute.Table fits head [4] [3] [0] :=
  readTable (a:=head) (V:=votes) headGood (readOne list4) (readOne list3) (readOne list0) (simBox runLast)

theorem covered : FourRoute.Tables fits head :=
  ⟨provedLow,provedWide,provedHigh,provedLast⟩
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4.Shared4
