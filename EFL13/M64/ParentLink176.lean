module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent176
public import EFL13.M64.Parent177
public import EFL13.M64.Parent178
public import EFL13.M64.Parent179
public import EFL13.M64.Parent180
public import EFL13.M64.Parent181
public import EFL13.M64.Parent182
public import EFL13.M64.Parent183
public import EFL13.M64.Parent184
public import EFL13.M64.Parent185
public import EFL13.M64.Parent186
public import EFL13.M64.Parent187
public import EFL13.M64.Parent188
public import EFL13.M64.Parent189
public import EFL13.M64.Parent190
public import EFL13.M64.Parent191
@[expose] public section

namespace EFL64Assembly.ParentLink176
theorem covered : CoversRange EFL64Geometry.ParentCoverage 176 192 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 176) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent176.covered
  · exact EFL64Geometry.Parent177.covered
  · exact EFL64Geometry.Parent178.covered
  · exact EFL64Geometry.Parent179.covered
  · exact EFL64Geometry.Parent180.covered
  · exact EFL64Geometry.Parent181.covered
  · exact EFL64Geometry.Parent182.covered
  · exact EFL64Geometry.Parent183.covered
  · exact EFL64Geometry.Parent184.covered
  · exact EFL64Geometry.Parent185.covered
  · exact EFL64Geometry.Parent186.covered
  · exact EFL64Geometry.Parent187.covered
  · exact EFL64Geometry.Parent188.covered
  · exact EFL64Geometry.Parent189.covered
  · exact EFL64Geometry.Parent190.covered
  · exact EFL64Geometry.Parent191.covered

end EFL64Assembly.ParentLink176
