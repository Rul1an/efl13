module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent112
public import EFL13.M64.Parent113
public import EFL13.M64.Parent114
public import EFL13.M64.Parent115
public import EFL13.M64.Parent116
public import EFL13.M64.Parent117
public import EFL13.M64.Parent118
public import EFL13.M64.Parent119
public import EFL13.M64.Parent120
public import EFL13.M64.Parent121
public import EFL13.M64.Parent122
public import EFL13.M64.Parent123
public import EFL13.M64.Parent124
public import EFL13.M64.Parent125
public import EFL13.M64.Parent126
public import EFL13.M64.Parent127
@[expose] public section

namespace EFL64Assembly.ParentLink112
theorem covered : CoversRange EFL64Geometry.ParentCoverage 112 128 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 112) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent112.covered
  · exact EFL64Geometry.Parent113.covered
  · exact EFL64Geometry.Parent114.covered
  · exact EFL64Geometry.Parent115.covered
  · exact EFL64Geometry.Parent116.covered
  · exact EFL64Geometry.Parent117.covered
  · exact EFL64Geometry.Parent118.covered
  · exact EFL64Geometry.Parent119.covered
  · exact EFL64Geometry.Parent120.covered
  · exact EFL64Geometry.Parent121.covered
  · exact EFL64Geometry.Parent122.covered
  · exact EFL64Geometry.Parent123.covered
  · exact EFL64Geometry.Parent124.covered
  · exact EFL64Geometry.Parent125.covered
  · exact EFL64Geometry.Parent126.covered
  · exact EFL64Geometry.Parent127.covered

end EFL64Assembly.ParentLink112
