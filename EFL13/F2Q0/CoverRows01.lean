module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data01
public import EFL13.F2Q0.Data02
public import EFL13.F2Q0.Data03
public import EFL13.F2Q0.Data04
public import EFL13.F2Q0.Data05
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_01 : (selectedMasks layers01).toFinset = active01.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_02 : (selectedMasks layers02).toFinset = active02.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_03 : (selectedMasks layers03).toFinset = active03.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_04 : (selectedMasks layers04).toFinset = active04.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_05 : (selectedMasks layers05).toFinset = active05.toFinset := by
  decide +kernel

end EFLF2Q0
