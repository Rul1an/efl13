module
import all Mathlib.Data.List.Sort
public import EFL13.SixAnchors.CoverData
@[expose] public section

namespace EFLSixAnchors
open EFLOuter

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_00 : coverD4_00.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_01 : coverD4_01.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_02 : coverD4_02.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_03 : coverD4_03.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_04 : coverD4_04.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_05 : coverD4_05.all (parentOK coverT5 4) = true := by decide +kernel

end EFLSixAnchors
