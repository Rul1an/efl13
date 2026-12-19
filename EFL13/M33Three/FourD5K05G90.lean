module
public import EFL13.M33Three.FourD5K05Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K05
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (5248::core) (later 5248 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 5248 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (5136::core) (later 5136 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 5136 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (4240::core) (later 4240 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 4240 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
(36505363846729081735071036392862783180557233971516961074352,[(4240, 7), (5248, 4)])]
theorem pivot95 : Solve 3 (2688::core) (later 2688 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 2688 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
(2146130089425578333350717682903118685528635540889115683863577,[(4240, 0), (5248, 6)])]
theorem pivot94 : Solve 3 (2576::core) (later 2576 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 2576 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
]
theorem pivot93 : Solve 3 (2192::core) (later 2192 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 2192 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
]
theorem pivot92 : Solve 3 (1168::core) (later 1168 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 1168 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
]
theorem pivot91 : Solve 3 (656::core) (later 656 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 656 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(1871048965092544707166435418190734979451806036490599571719753,[(656, 6), (1168, 0), (4240, 6)]),
(60960958901234653984986637177218017520989851918299977194047,[(2192, 7)])]
theorem pivot90 : Solve 3 (5376::core) (later 5376 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 5376 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K05
