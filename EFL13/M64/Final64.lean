module
public import EFL13.M64.Close64
public import EFL13.M64.ColourTotal
public import EFL13.M64.ParentTotal
@[expose] public section

namespace EFL64Geometry
theorem color_64 (F : EFL66.Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : EFL13Geometry.Linear F) (cover : EFL13Geometry.Covers F) (m : F.card = 64) :
    ∃ c, EFLPairs.Proper F c :=
  color_64_of_tables (EFL64Assembly.parents_of_range EFL64Assembly.ParentTotal.covered)
    (EFL64Assembly.tables_of_range EFL64Assembly.ColourTotal.covered) F size linear cover m

end EFL64Geometry
