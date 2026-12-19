module
public import EFL13.ShortEightCases.PackedDataEight
@[expose] public section
namespace EFLShortEight
open Finset

def packedTriangleTable : Array (List PackedMove) :=
  packedMoveTable.map (fun row => row.filter (fun m => m.cost == 1))

/-- The 18 edges among labels 1 through 7 other than the triangle on 1,2,3. -/
def sevenTriangleTarget : Nat := 268426752

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed_seven_checkpoint :
    packedCheck packedTriangleTable leafBitsSeven 18 sevenTriangleTarget fullSlotsBits 6 0 = true := by
  decide +kernel

end EFLShortEight
