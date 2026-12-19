module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent016
public import EFL13.M64.Parent017
public import EFL13.M64.Parent018
public import EFL13.M64.Parent019
public import EFL13.M64.Parent020
public import EFL13.M64.Parent021
public import EFL13.M64.Parent022
public import EFL13.M64.Parent023
public import EFL13.M64.Parent024
public import EFL13.M64.Parent025
public import EFL13.M64.Parent026
public import EFL13.M64.Parent027
public import EFL13.M64.Parent028
public import EFL13.M64.Parent029
public import EFL13.M64.Parent030
public import EFL13.M64.Parent031
@[expose] public section

namespace EFL64Assembly.ParentLink016
theorem covered : CoversRange EFL64Geometry.ParentCoverage 16 32 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 16) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent016.covered
  · exact EFL64Geometry.Parent017.covered
  · exact EFL64Geometry.Parent018.covered
  · exact EFL64Geometry.Parent019.covered
  · exact EFL64Geometry.Parent020.covered
  · exact EFL64Geometry.Parent021.covered
  · exact EFL64Geometry.Parent022.covered
  · exact EFL64Geometry.Parent023.covered
  · exact EFL64Geometry.Parent024.covered
  · exact EFL64Geometry.Parent025.covered
  · exact EFL64Geometry.Parent026.covered
  · exact EFL64Geometry.Parent027.covered
  · exact EFL64Geometry.Parent028.covered
  · exact EFL64Geometry.Parent029.covered
  · exact EFL64Geometry.Parent030.covered
  · exact EFL64Geometry.Parent031.covered

end EFL64Assembly.ParentLink016
