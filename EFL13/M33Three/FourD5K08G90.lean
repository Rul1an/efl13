module
public import EFL13.M33Three.FourD5K08Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K08
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (2624::core) (later 2624 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 2624 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (2592::core) (later 2592 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 2592 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (2576::core) (later 2576 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 2576 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Solve 3 (2128::core) (later 2128 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 2128 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
(1111240238693079368575963855261944082270840382773824736935773,[(2576, 4), (2592, 0)])]
theorem pivot94 : Solve 3 (1104::core) (later 1104 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 1104 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
]
theorem pivot93 : Solve 3 (592::core) (later 592 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 592 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
(86005552493346200583921211024446642358466774105462853243832,[(592, 9), (2592, 4)]),
(598151802369112937787237660128999724481605478582724127435393,[(2128, 10), (2624, 8)])]
theorem pivot92 : Solve 3 (5184::core) (later 5184 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 5184 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
(92522553438214891510871145982840988267544072804870379265091,[(592, 8), (2592, 4)]),
(323185001321458571438450024614847991433629594619801590086801,[(1104, 7), (2624, 8)])]
theorem pivot91 : Solve 3 (5152::core) (later 5152 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 5152 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(142485700348647480139627731149052738713747702705743224716200,[(592, 8)]),
(2169237102129247461040578125537201908179721323517395180642699,[(2128, 10), (2592, 5)])]
theorem pivot90 : Solve 3 (5136::core) (later 5136 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 5136 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K08
