module
import all Mathlib.Data.List.Sort
public import EFL13.SixAnchors.CoverData
@[expose] public section

namespace EFLSixAnchors
open EFLOuter

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_06 : coverD4_06.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_07 : coverD4_07.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_08 : coverD4_08.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_09 : coverD4_09.all (parentOK coverT5 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverK4_10 : coverD4_10.all (parentOK coverT5 4) = true := by decide +kernel

end EFLSixAnchors
