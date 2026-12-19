module
public import EFL13.M33Three.QuadNineRowStageLookup
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def sM1X0 : List Four := [([3, 12, 48], [], [], [])]
def levelM1 : Shelf := [sM1X0]
theorem numM1 : levelM1.length = 1 := by decide +kernel
end EFL13M33Three.QuadNine.NineRows.Track
