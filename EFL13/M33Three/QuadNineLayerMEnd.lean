module
public import EFL13.M33Three.QuadNineLayerM0End
public import EFL13.M33Three.QuadNineLayerM1End
public import EFL13.M33Three.QuadNineLayerM2End
public import EFL13.M33Three.QuadNineLayerM3End
public import EFL13.M33Three.QuadNineLayerM4End
public import EFL13.M33Three.QuadNineStageFour
public import EFL13.M33Three.QuadNineNineSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
theorem handlesM : Handles (3, 2, 2, 1) := by
  intro F L T S dis form
  exact Stage.viaFour T S dis form goodM0 goodM1 goodM2 goodM3 goodM4
end EFL13M33Three.QuadNine.NineRows.Track
