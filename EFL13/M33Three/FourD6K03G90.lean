module
public import EFL13.M33Three.FourD6K03Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD6K03
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (5376::core) (later 5376 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 5376 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (2688::core) (later 2688 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 2688 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (5184::core) (later 5184 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 5184 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Solve 3 (5152::core) (later 5152 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 5152 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
]
theorem pivot94 : Solve 3 (5136::core) (later 5136 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 5136 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
]
theorem pivot93 : Solve 3 (5128::core) (later 5128 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 5128 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
]
theorem pivot92 : Solve 3 (5124::core) (later 5124 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 5124 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
(1097077919068091583123579099849913618732615141664988833972914,[(2688, 2), (5128, 3), (5152, 9)]),
(970431805538485753470182115217355426117000321449434259535021,[(5124, 8)])]
theorem pivot91 : Solve 3 (4672::core) (later 4672 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 4672 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(360664150059183038154361336640365060770716577478748394795898,[(2688, 10), (5124, 8), (5128, 9)]),
(109560830927381532286087746960361694922110686238477232417560,[(5136, 7)])]
theorem pivot90 : Solve 3 (4640::core) (later 4640 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 4640 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD6K03
