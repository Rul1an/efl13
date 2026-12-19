module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data21
public import EFL13.F2Q0.Data22
public import EFL13.F2Q0.Data23
public import EFL13.F2Q0.Data24
public import EFL13.F2Q0.Data25
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_21 : (selectedMasks layers21).toFinset = active21.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_22 : (selectedMasks layers22).toFinset = active22.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_23 : (selectedMasks layers23).toFinset = active23.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_24 : (selectedMasks layers24).toFinset = active24.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_25 : (selectedMasks layers25).toFinset = active25.toFinset := by
  decide +kernel

end EFLF2Q0
