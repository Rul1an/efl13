module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data36
public import EFL13.F2Q0.Data37
public import EFL13.F2Q0.Data38
public import EFL13.F2Q0.Data39
public import EFL13.F2Q0.Data40
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_36 : (selectedMasks layers36).toFinset = active36.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_37 : (selectedMasks layers37).toFinset = active37.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_38 : (selectedMasks layers38).toFinset = active38.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_39 : (selectedMasks layers39).toFinset = active39.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_40 : (selectedMasks layers40).toFinset = active40.toFinset := by
  decide +kernel

end EFLF2Q0
