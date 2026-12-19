module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data11
public import EFL13.F2Q0.Data12
public import EFL13.F2Q0.Data13
public import EFL13.F2Q0.Data14
public import EFL13.F2Q0.Data15
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_11 : (selectedMasks layers11).toFinset = active11.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_12 : (selectedMasks layers12).toFinset = active12.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_13 : (selectedMasks layers13).toFinset = active13.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_14 : (selectedMasks layers14).toFinset = active14.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_15 : (selectedMasks layers15).toFinset = active15.toFinset := by
  decide +kernel

end EFLF2Q0
