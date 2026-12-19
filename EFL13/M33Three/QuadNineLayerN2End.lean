module
public import EFL13.M33Three.QuadNineLayerN2X0
public import EFL13.M33Three.QuadNineLayerN2X1
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
theorem goodN2 : Pass 2 2 levelN3 levelN2.flatten := combine (rest := [sN2X1,sN2X2,sN2X3,sN2X4,sN2X5]) solvedN2X0 (combine (rest := [sN2X2,sN2X3,sN2X4,sN2X5]) solvedN2X1 (combine (rest := [sN2X3,sN2X4,sN2X5]) solvedN2X2 (combine (rest := [sN2X4,sN2X5]) solvedN2X3 (combine (rest := [sN2X5]) solvedN2X4 (combine (rest := []) solvedN2X5 (nil))))))
end EFL13M33Three.QuadNine.NineRows.Track
