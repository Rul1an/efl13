module
public import EFL13.M33Three.FourD5K04Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K04
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (2688::core) (later 2688 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 2688 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (2576::core) (later 2576 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 2576 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (2320::core) (later 2320 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 2320 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Solve 3 (2192::core) (later 2192 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 2192 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
(2235538933495877191485318156752633236133730225117364984841688,[(2192, 3), (2688, 3)])]
theorem pivot94 : Solve 3 (1296::core) (later 1296 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 1296 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
(1088357362235165411019231308854937648030205627657128015649476,[(2320, 0), (2576, 10), (2688, 3)])]
theorem pivot93 : Solve 3 (1168::core) (later 1168 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 1168 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
]
theorem pivot92 : Solve 3 (656::core) (later 656 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 656 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
(85302374000388479748467883269402386389905645077742843187959,[(656, 8), (2576, 8)]),
(567988151793914474554602105034849683004954473047433189659176,[(1168, 9), (2688, 8)])]
theorem pivot91 : Solve 3 (5376::core) (later 5376 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 5376 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(372013250223308382843023510547410963527197154754158710628744,[(656, 8), (1296, 1), (2192, 4), (2320, 0)])]
theorem pivot90 : Solve 3 (5248::core) (later 5248 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 5248 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K04
