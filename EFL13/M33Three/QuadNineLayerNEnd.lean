module
public import EFL13.M33Three.QuadNineLayerN0End
public import EFL13.M33Three.QuadNineLayerN1End
public import EFL13.M33Three.QuadNineLayerN2End
public import EFL13.M33Three.QuadNineLayerN3End
public import EFL13.M33Three.QuadNineLayerN4End
public import EFL13.M33Three.QuadNineStageFour
public import EFL13.M33Three.QuadNineNineSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
theorem handlesN : Handles (2, 2, 2, 2) := by
  intro F L T S dis form
  exact Stage.viaFour T S dis form goodN0 goodN1 goodN2 goodN3 goodN4
end EFL13M33Three.QuadNine.NineRows.Track
