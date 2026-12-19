module
public import EFL13.M33Three.QuadNineRowStageLookup
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def sM2X0 : List Four := [([3, 12, 48], [5, 10], [], [])]
def sM2X1 : List Four := [([3, 12, 48], [5, 18], [], [])]
def sM2X2 : List Four := [([3, 12, 48], [5, 66], [], [])]
def sM2X3 : List Four := [([3, 12, 48], [5, 80], [], [])]
def sM2X4 : List Four := [([3, 12, 48], [5, 192], [], [])]
def sM2X5 : List Four := [([3, 12, 48], [65, 130], [], [])]
def sM2X6 : List Four := [([3, 12, 48], [65, 132], [], [])]
def sM2X7 : List Four := [([3, 12, 48], [65, 384], [], [])]
def levelM2 : Shelf := [sM2X0,sM2X1,sM2X2,sM2X3,sM2X4,sM2X5,sM2X6,sM2X7]
theorem numM2 : levelM2.length = 8 := by decide +kernel
end EFL13M33Three.QuadNine.NineRows.Track
