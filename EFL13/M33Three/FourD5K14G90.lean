module
public import EFL13.M33Three.FourD5K14Base
@[expose] public section
namespace EFL13M33Three.FourD5K14
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b100 : List Ticket := [
]
theorem pivot100 : Guard 4 3 3 (5376::core) (later 5376 xs101) := guard_row 4 3 core xs101 5376 27 b100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve100 : Guard 4 3 4 core xs100 := guarded_step pivot100 solve101
def b99 : List Ticket := [
]
theorem pivot99 : Guard 4 3 3 (5248::core) (later 5248 xs100) := guard_row 4 3 core xs100 5248 27 b99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve99 : Guard 4 3 4 core xs99 := guarded_step pivot99 solve100
def b98 : List Ticket := [
]
theorem pivot98 : Guard 4 3 3 (5184::core) (later 5184 xs99) := guard_row 4 3 core xs99 5184 27 b98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve98 : Guard 4 3 4 core xs98 := guarded_step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Guard 4 3 3 (4736::core) (later 4736 xs98) := guard_row 4 3 core xs98 4736 27 b97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve97 : Guard 4 3 4 core xs97 := guarded_step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Guard 4 3 3 (4672::core) (later 4672 xs97) := guard_row 4 3 core xs97 4672 27 b96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve96 : Guard 4 3 4 core xs96 := guarded_step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Guard 4 3 3 (4416::core) (later 4416 xs96) := guard_row 4 3 core xs96 4416 27 b95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve95 : Guard 4 3 4 core xs95 := guarded_step pivot95 solve96
def b94 : List Ticket := [
(104849771403995210336352985676412313843445952724674588409889768,[(4416, 1)]),
(238361030199255985091493663797294091931920330591012149995530288,[(4672, 9)]),
(140180373842225431979789567313350210838846099542623262627495956,[(5184, 6)])]
theorem pivot94 : Guard 4 3 3 (2688::core) (later 2688 xs95) := guard_row 4 3 core xs95 2688 27 b94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve94 : Guard 4 3 4 core xs94 := guarded_step pivot94 solve95
def b93 : List Ticket := [
(67259999063197423322496013324188369051026529575017832812605601,[(4416, 7)]),
(114165559688105083194356731272761208236684052061041501476543426,[(4736, 8)]),
(242265861899090421589116424598337396540794195131551631006375872,[(5184, 6)])]
theorem pivot93 : Guard 4 3 3 (2624::core) (later 2624 xs94) := guard_row 4 3 core xs94 2624 27 b93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve93 : Guard 4 3 4 core xs93 := guarded_step pivot93 solve94
def b92 : List Ticket := [
(83759521216865447079341557883289522914699257855306348059829730,[(4416, 8)]),
(41672018667586227563494912789293662187861897922625903683132226,[(4672, 0), (5248, 2)]),
(22502596780054046265873027562852859730173312085967645189661093,[(4736, 6)])]
theorem pivot92 : Guard 4 3 3 (2592::core) (later 2592 xs93) := guard_row 4 3 core xs93 2592 27 b92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve92 : Guard 4 3 4 core xs92 := guarded_step pivot92 solve93
def b91 : List Ticket := [
(135125466814136860583839137466034209571658100092311501518591154,[(2592, 8), (2688, 8), (4736, 9), (5184, 9)]),
(22731667874848480684994250528942809426141061123682763902281173,[(4672, 6), (5248, 0), (5376, 0)])]
theorem pivot91 : Guard 4 3 3 (2368::core) (later 2368 xs92) := guard_row 4 3 core xs92 2368 27 b91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve91 : Guard 4 3 4 core xs91 := guarded_step pivot91 solve92
def b90 : List Ticket := [
(219723132177541278444519451556664680817280825778084160707770032,[(2624, 6), (4416, 2)]),
(67184542101422904370350130900015360884241312630935650657692178,[(2688, 6), (5376, 3)]),
(21806845957014794983166501826726309941179538771053696927638581,[(4672, 6), (4736, 8)])]
theorem pivot90 : Guard 4 3 3 (2336::core) (later 2336 xs91) := guard_row 4 3 core xs91 2336 27 b90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve90 : Guard 4 3 4 core xs90 := guarded_step pivot90 solve91
end EFL13M33Three.FourD5K14
