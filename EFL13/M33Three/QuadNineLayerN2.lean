module
public import EFL13.M33Three.QuadNineRowStageLookup
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def sN2X0 : List Four := [([3, 12], [5, 10], [], [])]
def sN2X1 : List Four := [([3, 12], [5, 18], [], [])]
def sN2X2 : List Four := [([3, 12], [5, 48], [], [])]
def sN2X3 : List Four := [([3, 12], [17, 36], [], [])]
def sN2X4 : List Four := [([3, 12], [17, 96], [], [])]
def sN2X5 : List Four := [([3, 12], [48, 192], [], [])]
def levelN2 : Shelf := [sN2X0,sN2X1,sN2X2,sN2X3,sN2X4,sN2X5]
theorem numN2 : levelN2.length = 6 := by decide +kernel
end EFL13M33Three.QuadNine.NineRows.Track
