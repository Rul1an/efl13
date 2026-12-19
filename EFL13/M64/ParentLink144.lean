module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent144
public import EFL13.M64.Parent145
public import EFL13.M64.Parent146
public import EFL13.M64.Parent147
public import EFL13.M64.Parent148
public import EFL13.M64.Parent149
public import EFL13.M64.Parent150
public import EFL13.M64.Parent151
public import EFL13.M64.Parent152
public import EFL13.M64.Parent153
public import EFL13.M64.Parent154
public import EFL13.M64.Parent155
public import EFL13.M64.Parent156
public import EFL13.M64.Parent157
public import EFL13.M64.Parent158
public import EFL13.M64.Parent159
@[expose] public section

namespace EFL64Assembly.ParentLink144
theorem covered : CoversRange EFL64Geometry.ParentCoverage 144 160 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 144) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent144.covered
  · exact EFL64Geometry.Parent145.covered
  · exact EFL64Geometry.Parent146.covered
  · exact EFL64Geometry.Parent147.covered
  · exact EFL64Geometry.Parent148.covered
  · exact EFL64Geometry.Parent149.covered
  · exact EFL64Geometry.Parent150.covered
  · exact EFL64Geometry.Parent151.covered
  · exact EFL64Geometry.Parent152.covered
  · exact EFL64Geometry.Parent153.covered
  · exact EFL64Geometry.Parent154.covered
  · exact EFL64Geometry.Parent155.covered
  · exact EFL64Geometry.Parent156.covered
  · exact EFL64Geometry.Parent157.covered
  · exact EFL64Geometry.Parent158.covered
  · exact EFL64Geometry.Parent159.covered

end EFL64Assembly.ParentLink144
