module
public import EFL13.M33Three.QuadNinePinRoot0
public import EFL13.M33Three.QuadNinePinRoot1
public import EFL13.M33Three.QuadNinePinRoot2
public import EFL13.M33Three.QuadNinePinRoot3
public import EFL13.M33Three.QuadNinePinRoot4
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 4200000
theorem pinRoots : ∀ t ∈ duo8, PinBank t := by
  intro t h
  simp only [duo8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact PinRoot0.done
  · exact PinRoot1.done
  · exact PinRoot2.done
  · exact PinRoot3.done
  · exact PinRoot4.done
end EFL13M33Three.QuadNine
