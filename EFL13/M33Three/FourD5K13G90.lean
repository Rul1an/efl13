module
public import EFL13.M33Three.FourD5K13Base
@[expose] public section
namespace EFL13M33Three.FourD5K13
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
theorem pivot97 : Guard 4 3 3 (5152::core) (later 5152 xs98) := guard_row 4 3 core xs98 5152 27 b97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve97 : Guard 4 3 4 core xs97 := guarded_step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Guard 4 3 3 (4416::core) (later 4416 xs97) := guard_row 4 3 core xs97 4416 27 b96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve96 : Guard 4 3 4 core xs96 := guarded_step pivot96 solve97
def b95 : List Ticket := [
(37370048335968521795106237958042140635646354517737960539739223,[(4416, 8)])]
theorem pivot95 : Guard 4 3 3 (4256::core) (later 4256 xs96) := guard_row 4 3 core xs96 4256 27 b95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve95 : Guard 4 3 4 core xs95 := guarded_step pivot95 solve96
def b94 : List Ticket := [
(11495909561121122527465681691051966203013001144265569275103656,[(4256, 7), (5184, 3)]),
(154609075415581806813454545375820537531176303299003449488319248,[(4416, 7)]),
(239511834893389760897767705694551633013234051471962745362873152,[(5152, 6)])]
theorem pivot94 : Guard 4 3 3 (2816::core) (later 2816 xs95) := guard_row 4 3 core xs95 2816 27 b94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve94 : Guard 4 3 4 core xs94 := guarded_step pivot94 solve95
def b93 : List Ticket := [
(12720056819351275999359706606626397776652662222210072089086370,[(4256, 7)]),
(89822399438519978154077338604565009538425040516452088887784802,[(4416, 5)]),
(298992376860365064946112452301635825830440552646493896150243080,[(5152, 9)]),
(209967658018556656091100564668880200667371067754934070952713124,[(5184, 6)])]
theorem pivot93 : Guard 4 3 3 (2688::core) (later 2688 xs94) := guard_row 4 3 core xs94 2688 27 b93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve93 : Guard 4 3 4 core xs93 := guarded_step pivot93 solve94
def b92 : List Ticket := [
(131532911703216158732659036946034894143315233714470645485160872,[(4256, 7)]),
(182975879317477463659570400853298070945791183336547500894809125,[(4416, 9), (5376, 7)]),
(207201790522485664277373207781106259444732193781386076934911760,[(5152, 9)])]
theorem pivot92 : Guard 4 3 3 (2624::core) (later 2624 xs93) := guard_row 4 3 core xs93 2624 27 b92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve92 : Guard 4 3 4 core xs92 := guarded_step pivot92 solve93
def b91 : List Ticket := [
(131606822053066799224857355444204923590698684508728015766371488,[(4256, 7), (4416, 0)]),
(294661113890718866195968440858145315626254520928184156347147690,[(5152, 6), (5248, 9)])]
theorem pivot91 : Guard 4 3 3 (2592::core) (later 2592 xs92) := guard_row 4 3 core xs92 2592 27 b91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve91 : Guard 4 3 4 core xs91 := guarded_step pivot91 solve92
def b90 : List Ticket := [
(185544543846222910190412886598272228481046261624447567015072338,[(2592, 6), (2688, 4), (5248, 6)]),
(148349707883662621718373784666931357513140511555433391370850578,[(4256, 8), (5152, 6)])]
theorem pivot90 : Guard 4 3 3 (2368::core) (later 2368 xs91) := guard_row 4 3 core xs91 2368 27 b90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve90 : Guard 4 3 4 core xs90 := guarded_step pivot90 solve91
end EFL13M33Three.FourD5K13
