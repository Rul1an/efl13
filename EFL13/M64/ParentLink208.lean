module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent208
public import EFL13.M64.Parent209
public import EFL13.M64.Parent210
public import EFL13.M64.Parent211
public import EFL13.M64.Parent212
public import EFL13.M64.Parent213
public import EFL13.M64.Parent214
public import EFL13.M64.Parent215
public import EFL13.M64.Parent216
public import EFL13.M64.Parent217
public import EFL13.M64.Parent218
public import EFL13.M64.Parent219
public import EFL13.M64.Parent220
public import EFL13.M64.Parent221
public import EFL13.M64.Parent222
public import EFL13.M64.Parent223
@[expose] public section

namespace EFL64Assembly.ParentLink208
theorem covered : CoversRange EFL64Geometry.ParentCoverage 208 224 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 208) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent208.covered
  · exact EFL64Geometry.Parent209.covered
  · exact EFL64Geometry.Parent210.covered
  · exact EFL64Geometry.Parent211.covered
  · exact EFL64Geometry.Parent212.covered
  · exact EFL64Geometry.Parent213.covered
  · exact EFL64Geometry.Parent214.covered
  · exact EFL64Geometry.Parent215.covered
  · exact EFL64Geometry.Parent216.covered
  · exact EFL64Geometry.Parent217.covered
  · exact EFL64Geometry.Parent218.covered
  · exact EFL64Geometry.Parent219.covered
  · exact EFL64Geometry.Parent220.covered
  · exact EFL64Geometry.Parent221.covered
  · exact EFL64Geometry.Parent222.covered
  · exact EFL64Geometry.Parent223.covered

end EFL64Assembly.ParentLink208
