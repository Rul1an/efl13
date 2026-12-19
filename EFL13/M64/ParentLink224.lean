module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent224
public import EFL13.M64.Parent225
public import EFL13.M64.Parent226
public import EFL13.M64.Parent227
public import EFL13.M64.Parent228
public import EFL13.M64.Parent229
public import EFL13.M64.Parent230
public import EFL13.M64.Parent231
public import EFL13.M64.Parent232
public import EFL13.M64.Parent233
public import EFL13.M64.Parent234
public import EFL13.M64.Parent235
public import EFL13.M64.Parent236
public import EFL13.M64.Parent237
public import EFL13.M64.Parent238
public import EFL13.M64.Parent239
@[expose] public section

namespace EFL64Assembly.ParentLink224
theorem covered : CoversRange EFL64Geometry.ParentCoverage 224 240 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 224) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent224.covered
  · exact EFL64Geometry.Parent225.covered
  · exact EFL64Geometry.Parent226.covered
  · exact EFL64Geometry.Parent227.covered
  · exact EFL64Geometry.Parent228.covered
  · exact EFL64Geometry.Parent229.covered
  · exact EFL64Geometry.Parent230.covered
  · exact EFL64Geometry.Parent231.covered
  · exact EFL64Geometry.Parent232.covered
  · exact EFL64Geometry.Parent233.covered
  · exact EFL64Geometry.Parent234.covered
  · exact EFL64Geometry.Parent235.covered
  · exact EFL64Geometry.Parent236.covered
  · exact EFL64Geometry.Parent237.covered
  · exact EFL64Geometry.Parent238.covered
  · exact EFL64Geometry.Parent239.covered

end EFL64Assembly.ParentLink224
