module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data31
public import EFL13.F2Q0.Data32
public import EFL13.F2Q0.Data33
public import EFL13.F2Q0.Data34
public import EFL13.F2Q0.Data35
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_31 : (selectedMasks layers31).toFinset = active31.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_32 : (selectedMasks layers32).toFinset = active32.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_33 : (selectedMasks layers33).toFinset = active33.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_34 : (selectedMasks layers34).toFinset = active34.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_35 : (selectedMasks layers35).toFinset = active35.toFinset := by
  decide +kernel

end EFLF2Q0
