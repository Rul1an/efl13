module
public import EFL13.F2Q0.CoverDomain
public import EFL13.F2Q0.Data06
public import EFL13.F2Q0.Data07
public import EFL13.F2Q0.Data08
public import EFL13.F2Q0.Data09
public import EFL13.F2Q0.Data10
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_06 : (selectedMasks layers06).toFinset = active06.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_07 : (selectedMasks layers07).toFinset = active07.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_08 : (selectedMasks layers08).toFinset = active08.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_09 : (selectedMasks layers09).toFinset = active09.toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem active_row_10 : (selectedMasks layers10).toFinset = active10.toFinset := by
  decide +kernel

end EFLF2Q0
