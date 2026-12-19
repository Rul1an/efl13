module
public import EFL13.M33Three.QuadNineTwinRow0
public import EFL13.M33Three.QuadNineTwinRow1
public import EFL13.M33Three.QuadNineTwinRow2
public import EFL13.M33Three.QuadNineTwinRow3
public import EFL13.M33Three.QuadNineTwinRow4
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 4200000
theorem twinRoots : ∀ t ∈ duo8, Twins t := by
  intro t h
  simp only [duo8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact TwinRow0.done
  · exact TwinRow1.done
  · exact TwinRow2.done
  · exact TwinRow3.done
  · exact TwinRow4.done
end EFL13M33Three.QuadNine
