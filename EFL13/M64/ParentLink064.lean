module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent064
public import EFL13.M64.Parent065
public import EFL13.M64.Parent066
public import EFL13.M64.Parent067
public import EFL13.M64.Parent068
public import EFL13.M64.Parent069
public import EFL13.M64.Parent070
public import EFL13.M64.Parent071
public import EFL13.M64.Parent072
public import EFL13.M64.Parent073
public import EFL13.M64.Parent074
public import EFL13.M64.Parent075
public import EFL13.M64.Parent076
public import EFL13.M64.Parent077
public import EFL13.M64.Parent078
public import EFL13.M64.Parent079
@[expose] public section

namespace EFL64Assembly.ParentLink064
theorem covered : CoversRange EFL64Geometry.ParentCoverage 64 80 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 64) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent064.covered
  · exact EFL64Geometry.Parent065.covered
  · exact EFL64Geometry.Parent066.covered
  · exact EFL64Geometry.Parent067.covered
  · exact EFL64Geometry.Parent068.covered
  · exact EFL64Geometry.Parent069.covered
  · exact EFL64Geometry.Parent070.covered
  · exact EFL64Geometry.Parent071.covered
  · exact EFL64Geometry.Parent072.covered
  · exact EFL64Geometry.Parent073.covered
  · exact EFL64Geometry.Parent074.covered
  · exact EFL64Geometry.Parent075.covered
  · exact EFL64Geometry.Parent076.covered
  · exact EFL64Geometry.Parent077.covered
  · exact EFL64Geometry.Parent078.covered
  · exact EFL64Geometry.Parent079.covered

end EFL64Assembly.ParentLink064
