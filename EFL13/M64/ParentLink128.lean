module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent128
public import EFL13.M64.Parent129
public import EFL13.M64.Parent130
public import EFL13.M64.Parent131
public import EFL13.M64.Parent132
public import EFL13.M64.Parent133
public import EFL13.M64.Parent134
public import EFL13.M64.Parent135
public import EFL13.M64.Parent136
public import EFL13.M64.Parent137
public import EFL13.M64.Parent138
public import EFL13.M64.Parent139
public import EFL13.M64.Parent140
public import EFL13.M64.Parent141
public import EFL13.M64.Parent142
public import EFL13.M64.Parent143
@[expose] public section

namespace EFL64Assembly.ParentLink128
theorem covered : CoversRange EFL64Geometry.ParentCoverage 128 144 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 128) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent128.covered
  · exact EFL64Geometry.Parent129.covered
  · exact EFL64Geometry.Parent130.covered
  · exact EFL64Geometry.Parent131.covered
  · exact EFL64Geometry.Parent132.covered
  · exact EFL64Geometry.Parent133.covered
  · exact EFL64Geometry.Parent134.covered
  · exact EFL64Geometry.Parent135.covered
  · exact EFL64Geometry.Parent136.covered
  · exact EFL64Geometry.Parent137.covered
  · exact EFL64Geometry.Parent138.covered
  · exact EFL64Geometry.Parent139.covered
  · exact EFL64Geometry.Parent140.covered
  · exact EFL64Geometry.Parent141.covered
  · exact EFL64Geometry.Parent142.covered
  · exact EFL64Geometry.Parent143.covered

end EFL64Assembly.ParentLink128
