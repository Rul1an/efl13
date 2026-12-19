module
public import EFL13.M33Three.FourD5K09Base
public import EFL13.M33Three.FourRowQuick
@[expose] public section
namespace EFL13M33Three.FourD5K09
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b98 : List Ticket := [
]
theorem pivot98 : Solve 3 (2688::core) (later 2688 xs99) := EFL13M33Three.FourSpare.Quick.row core xs99 2688 b98 (by decide +kernel)
theorem solve98 : Solve 4 core xs98 := FourSpare.step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Solve 3 (2624::core) (later 2624 xs98) := EFL13M33Three.FourSpare.Quick.row core xs98 2624 b97 (by decide +kernel)
theorem solve97 : Solve 4 core xs97 := FourSpare.step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Solve 3 (2368::core) (later 2368 xs97) := EFL13M33Three.FourSpare.Quick.row core xs97 2368 b96 (by decide +kernel)
theorem solve96 : Solve 4 core xs96 := FourSpare.step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Solve 3 (1344::core) (later 1344 xs96) := EFL13M33Three.FourSpare.Quick.row core xs96 1344 b95 (by decide +kernel)
theorem solve95 : Solve 4 core xs95 := FourSpare.step pivot95 solve96
def b94 : List Ticket := [
(971258717780148684297899119239337189547232487766265589127405,[(2368, 7), (2688, 3)])]
theorem pivot94 : Solve 3 (5376::core) (later 5376 xs95) := EFL13M33Three.FourSpare.Quick.row core xs95 5376 b94 (by decide +kernel)
theorem solve94 : Solve 4 core xs94 := FourSpare.step pivot94 solve95
def b93 : List Ticket := [
(2273772514592336741323608463765220220945518655114848401804578,[(1344, 10), (2368, 7)])]
theorem pivot93 : Solve 3 (5248::core) (later 5248 xs94) := EFL13M33Three.FourSpare.Quick.row core xs94 5248 b93 (by decide +kernel)
theorem solve93 : Solve 4 core xs93 := FourSpare.step pivot93 solve94
def b92 : List Ticket := [
(1890461268823890927043472812088158712722651455454579376869727,[(2368, 7), (2688, 2)])]
theorem pivot92 : Solve 3 (5184::core) (later 5184 xs93) := EFL13M33Three.FourSpare.Quick.row core xs93 5184 b92 (by decide +kernel)
theorem solve92 : Solve 4 core xs92 := FourSpare.step pivot92 solve93
def b91 : List Ticket := [
(256212786876950091606369761352572419227126700126331707663361,[(1344, 7)]),
(1827734910902940327187416966209720678062165704848190516325422,[(2368, 7), (5376, 7)])]
theorem pivot91 : Solve 3 (4736::core) (later 4736 xs92) := EFL13M33Three.FourSpare.Quick.row core xs92 4736 b91 (by decide +kernel)
theorem solve91 : Solve 4 core xs91 := FourSpare.step pivot91 solve92
def b90 : List Ticket := [
(1490131106383581814423608735740338690180500646858865126899172,[(1344, 10), (2368, 1)]),
(1513693215010795233882174189159743729430099480407225655355712,[(2688, 6), (5248, 6), (5376, 1)])]
theorem pivot90 : Solve 3 (4672::core) (later 4672 xs91) := EFL13M33Three.FourSpare.Quick.row core xs91 4672 b90 (by decide +kernel)
theorem solve90 : Solve 4 core xs90 := FourSpare.step pivot90 solve91
end EFL13M33Three.FourD5K09
