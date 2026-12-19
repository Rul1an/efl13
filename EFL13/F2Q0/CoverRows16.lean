module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data16
public import EFL13.F2Q0.Data17
public import EFL13.F2Q0.Data18
public import EFL13.F2Q0.Data19
public import EFL13.F2Q0.Data20
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_16 : (selectedMasks layers16).toFinset = active16.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_17 : (selectedMasks layers17).toFinset = active17.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_18 : (selectedMasks layers18).toFinset = active18.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_19 : (selectedMasks layers19).toFinset = active19.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_20 : (selectedMasks layers20).toFinset = active20.toFinset := by
  decide +kernel

end EFLF2Q0
