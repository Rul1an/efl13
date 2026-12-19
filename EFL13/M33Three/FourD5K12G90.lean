module
public import EFL13.M33Three.FourD5K12Base
@[expose] public section
namespace EFL13M33Three.FourD5K12
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b99 : List Ticket := [
]
theorem pivot99 : Guard 3 3 3 (5376::core) (later 5376 xs100) := guard_row 3 3 core xs100 5376 9 b99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve99 : Guard 3 3 4 core xs99 := guarded_step pivot99 solve100
def b98 : List Ticket := [
]
theorem pivot98 : Guard 3 3 3 (5152::core) (later 5152 xs99) := guard_row 3 3 core xs99 5152 9 b98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve98 : Guard 3 3 4 core xs98 := guarded_step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Guard 3 3 3 (4640::core) (later 4640 xs98) := guard_row 3 3 core xs98 4640 9 b97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve97 : Guard 3 3 4 core xs97 := guarded_step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Guard 3 3 3 (4384::core) (later 4384 xs97) := guard_row 3 3 core xs97 4384 9 b96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve96 : Guard 3 3 4 core xs96 := guarded_step pivot96 solve97
def b95 : List Ticket := [
(55952489161124777509597586697440120870550294465748467535279395,[(4384, 9)]),
(33566656768688969196490052711332663183897695576703661705467542,[(4640, 0)])]
theorem pivot95 : Guard 3 3 3 (2688::core) (later 2688 xs96) := guard_row 3 3 core xs96 2688 9 b95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve95 : Guard 3 3 4 core xs95 := guarded_step pivot95 solve96
def b94 : List Ticket := [
(197698120792553904289622381728117306091356375481467744307823649,[(4384, 8)])]
theorem pivot94 : Guard 3 3 3 (2592::core) (later 2592 xs95) := guard_row 3 3 core xs95 2592 9 b94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve94 : Guard 3 3 4 core xs94 := guarded_step pivot94 solve95
def b93 : List Ticket := [
(208962366287032270678453487413837412078616937885043829229409281,[(2688, 6), (4640, 0), (5152, 0)])]
theorem pivot93 : Guard 3 3 3 (2336::core) (later 2336 xs94) := guard_row 3 3 core xs94 2336 9 b93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve93 : Guard 3 3 4 core xs93 := guarded_step pivot93 solve94
def b92 : List Ticket := [
(11508594708451933218092478955879451976550972757346668907393316,[(4384, 7), (5152, 7)])]
theorem pivot92 : Guard 3 3 3 (2208::core) (later 2208 xs93) := guard_row 3 3 core xs93 2208 9 b92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve92 : Guard 3 3 4 core xs92 := guarded_step pivot92 solve93
def b91 : List Ticket := [
(69428793816695912612503917596758295327962153940109208756546080,[(2208, 7), (4640, 1)])]
theorem pivot91 : Guard 3 3 3 (1312::core) (later 1312 xs92) := guard_row 3 3 core xs92 1312 9 b91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve91 : Guard 3 3 4 core xs91 := guarded_step pivot91 solve92
def b90 : List Ticket := [
(232390328652121015367027967996948667980286488634870749176430004,[(2336, 10), (2592, 6), (4640, 5)]),
(305509689479389968731163032933269066336870255127427675248714256,[(2688, 10)])]
theorem pivot90 : Guard 3 3 3 (1184::core) (later 1184 xs91) := guard_row 3 3 core xs91 1184 9 b90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve90 : Guard 3 3 4 core xs90 := guarded_step pivot90 solve91
end EFL13M33Three.FourD5K12
