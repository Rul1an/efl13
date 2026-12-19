module
public import EFL13.M33Three.FourD5K02Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K02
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
(1441046352914512121597659415841295524462207315639116078491186,[(2688, 6)]),
(1486514312518386021167202745583390008984943417751139218537727,[(5124, 8), (5152, 2)]),
(528501332604926731461650019522501157027474313106023529328542,[(5128, 7)])]
theorem pivot91 : Solve 3 (4672::core) (later 4672 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 4672 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(1152009991077710144473825294807500028863568141105333885835766,[(2688, 8), (5124, 8), (5376, 7)]),
(1173421278074968028591474982581826029947965210315076104997275,[(5128, 7)])]
theorem pivot90 : Solve 3 (4640::core) (later 4640 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 4640 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K02
