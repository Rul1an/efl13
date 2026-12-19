module
public import EFL13.M33Three.FourD5K06Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K06
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (2592::core) (later 2592 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 2592 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (2576::core) (later 2576 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 2576 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (2336::core) (later 2336 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 2336 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Solve 3 (2320::core) (later 2320 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 2320 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
(1663878752657745536726006994083979539219725691648915653362025,[(2320, 8)])]
theorem pivot94 : Solve 3 (1312::core) (later 1312 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 1312 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
(1769753188368262515561574111046801589432184533846444224913347,[(2336, 7), (2576, 6)])]
theorem pivot93 : Solve 3 (1296::core) (later 1296 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 1296 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
(1317215086693310637219844475425010903298836745373827893527029,[(2320, 7)]),
(61754785672049136441866804560431593967944468498560235112633,[(2336, 8)])]
theorem pivot92 : Solve 3 (5376::core) (later 5376 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 5376 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
(820487800869072976940492621358562963567908847249685860089853,[(1296, 7), (2320, 0), (2592, 4)])]
theorem pivot91 : Solve 3 (5152::core) (later 5152 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 5152 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(2166734146127648549256345720094163691911623557914346084474973,[(1312, 9), (2336, 1)]),
(1964202873167215475316468470977452111133357213483479818075395,[(2320, 10)])]
theorem pivot90 : Solve 3 (5136::core) (later 5136 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 5136 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K06
