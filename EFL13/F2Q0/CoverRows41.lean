module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data41
public import EFL13.F2Q0.Data42
public import EFL13.F2Q0.Data43
public import EFL13.F2Q0.Data44
public import EFL13.F2Q0.Data45
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_41 : (selectedMasks layers41).toFinset = active41.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_42 : (selectedMasks layers42).toFinset = active42.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_43 : (selectedMasks layers43).toFinset = active43.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_44 : (selectedMasks layers44).toFinset = active44.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_45 : (selectedMasks layers45).toFinset = active45.toFinset := by
  decide +kernel

end EFLF2Q0
