module
public import EFL13.Rank5Local.CyclicModel
@[expose] public section
namespace EFLCyclicSupply
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem geo0 : Geometry 0 := by unfold Geometry; decide +kernel
theorem geo1 : Geometry 1 := by unfold Geometry; decide +kernel
theorem geo2 : Geometry 2 := by unfold Geometry; decide +kernel
theorem geo3 : Geometry 3 := by unfold Geometry; decide +kernel
theorem geo4 : Geometry 4 := by unfold Geometry; decide +kernel
theorem geo5 : Geometry 5 := by unfold Geometry; decide +kernel
theorem geo6 : Geometry 6 := by unfold Geometry; decide +kernel
theorem geo7 : Geometry 7 := by unfold Geometry; decide +kernel
theorem geo8 : Geometry 8 := by unfold Geometry; decide +kernel
theorem geo9 : Geometry 9 := by unfold Geometry; decide +kernel
theorem geo10 : Geometry 10 := by unfold Geometry; decide +kernel
theorem geo11 : Geometry 11 := by unfold Geometry; decide +kernel
theorem geometries (p : Fin 12) : Geometry p := by
  fin_cases p <;> first | exact geo0 | exact geo1 | exact geo2 | exact geo3 | exact geo4 | exact geo5 | exact geo6 | exact geo7 | exact geo8 | exact geo9 | exact geo10 | exact geo11
end EFLCyclicSupply
