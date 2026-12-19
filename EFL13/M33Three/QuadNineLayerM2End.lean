module
public import EFL13.M33Three.QuadNineLayerM2X0
public import EFL13.M33Three.QuadNineLayerM2X1
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
theorem goodM2 : Pass 2 2 levelM3 levelM2.flatten := combine (rest := [sM2X1,sM2X2,sM2X3,sM2X4,sM2X5,sM2X6,sM2X7]) solvedM2X0 (combine (rest := [sM2X2,sM2X3,sM2X4,sM2X5,sM2X6,sM2X7]) solvedM2X1 (combine (rest := [sM2X3,sM2X4,sM2X5,sM2X6,sM2X7]) solvedM2X2 (combine (rest := [sM2X4,sM2X5,sM2X6,sM2X7]) solvedM2X3 (combine (rest := [sM2X5,sM2X6,sM2X7]) solvedM2X4 (combine (rest := [sM2X6,sM2X7]) solvedM2X5 (combine (rest := [sM2X7]) solvedM2X6 (combine (rest := []) solvedM2X7 (nil))))))))
end EFL13M33Three.QuadNine.NineRows.Track
