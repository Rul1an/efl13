module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent160
public import EFL13.M64.Parent161
public import EFL13.M64.Parent162
public import EFL13.M64.Parent163
public import EFL13.M64.Parent164
public import EFL13.M64.Parent165
public import EFL13.M64.Parent166
public import EFL13.M64.Parent167
public import EFL13.M64.Parent168
public import EFL13.M64.Parent169
public import EFL13.M64.Parent170
public import EFL13.M64.Parent171
public import EFL13.M64.Parent172
public import EFL13.M64.Parent173
public import EFL13.M64.Parent174
public import EFL13.M64.Parent175
@[expose] public section

namespace EFL64Assembly.ParentLink160
theorem covered : CoversRange EFL64Geometry.ParentCoverage 160 176 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 160) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent160.covered
  · exact EFL64Geometry.Parent161.covered
  · exact EFL64Geometry.Parent162.covered
  · exact EFL64Geometry.Parent163.covered
  · exact EFL64Geometry.Parent164.covered
  · exact EFL64Geometry.Parent165.covered
  · exact EFL64Geometry.Parent166.covered
  · exact EFL64Geometry.Parent167.covered
  · exact EFL64Geometry.Parent168.covered
  · exact EFL64Geometry.Parent169.covered
  · exact EFL64Geometry.Parent170.covered
  · exact EFL64Geometry.Parent171.covered
  · exact EFL64Geometry.Parent172.covered
  · exact EFL64Geometry.Parent173.covered
  · exact EFL64Geometry.Parent174.covered
  · exact EFL64Geometry.Parent175.covered

end EFL64Assembly.ParentLink160
