module
public import EFL13.M33Three.FourD5K10Base
@[expose] public section
namespace EFL13M33Three.FourD5K10
open EFL13M33Three FourSpare ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def b99 : List Ticket := [
]
theorem pivot99 : Guard 3 3 3 (2688::core) (later 2688 xs100) := guard_row 3 3 core xs100 2688 9 b99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve99 : Guard 3 3 4 core xs99 := guarded_step pivot99 solve100
def b98 : List Ticket := [
]
theorem pivot98 : Guard 3 3 3 (2624::core) (later 2624 xs99) := guard_row 3 3 core xs99 2624 9 b98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve98 : Guard 3 3 4 core xs98 := guarded_step pivot98 solve99
def b97 : List Ticket := [
]
theorem pivot97 : Guard 3 3 3 (2592::core) (later 2592 xs98) := guard_row 3 3 core xs98 2592 9 b97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve97 : Guard 3 3 4 core xs97 := guarded_step pivot97 solve98
def b96 : List Ticket := [
]
theorem pivot96 : Guard 3 3 3 (2576::core) (later 2576 xs97) := guard_row 3 3 core xs97 2576 9 b96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve96 : Guard 3 3 4 core xs96 := guarded_step pivot96 solve97
def b95 : List Ticket := [
]
theorem pivot95 : Guard 3 3 3 (2208::core) (later 2208 xs96) := guard_row 3 3 core xs96 2208 9 b95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve95 : Guard 3 3 4 core xs95 := guarded_step pivot95 solve96
def b94 : List Ticket := [
(229109123873547707197680756740462058093450809996260924772355414,[(2208, 7), (2688, 2)])]
theorem pivot94 : Guard 3 3 3 (2128::core) (later 2128 xs95) := guard_row 3 3 core xs95 2128 9 b94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve94 : Guard 3 3 4 core xs94 := guarded_step pivot94 solve95
def b93 : List Ticket := [
(49467656524492089542278493110349708734602548791206358943908809,[(2128, 10), (2592, 1)]),
(175743915635602587784804150597146471830568694732719536230122770,[(2576, 6), (2624, 8)])]
theorem pivot93 : Guard 3 3 3 (1184::core) (later 1184 xs94) := guard_row 3 3 core xs94 1184 9 b93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve93 : Guard 3 3 4 core xs93 := guarded_step pivot93 solve94
def b92 : List Ticket := [
(155152216785441597577537721323918938414167686860999308156189616,[(1184, 9), (2208, 2), (2576, 1)]),
(58473063460312385001761551151698702470876873704991402517044630,[(2592, 6)])]
theorem pivot92 : Guard 3 3 3 (1104::core) (later 1104 xs93) := guard_row 3 3 core xs93 1104 9 b92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve92 : Guard 3 3 4 core xs92 := guarded_step pivot92 solve93
def b91 : List Ticket := [
(172274417914673754866231166530311722030840010029541700558311833,[(1104, 9)]),
(79205479729894515610345734410845481094245475440691329864395106,[(2128, 7)])]
theorem pivot91 : Guard 3 3 3 (672::core) (later 672 xs92) := guard_row 3 3 core xs92 672 9 b91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve91 : Guard 3 3 4 core xs91 := guarded_step pivot91 solve92
def b90 : List Ticket := [
(140086028103129809865369436162960797925079440277179546195895626,[(672, 4), (2688, 2)]),
(39992363771928687435121737456633749105248160943222900993675994,[(1184, 7)])]
theorem pivot90 : Guard 3 3 3 (592::core) (later 592 xs91) := guard_row 3 3 core xs91 592 9 b90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem solve90 : Guard 3 3 4 core xs90 := guarded_step pivot90 solve91
end EFL13M33Three.FourD5K10
