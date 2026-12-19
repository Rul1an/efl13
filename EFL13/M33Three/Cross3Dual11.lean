module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData11
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Dual11
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 11 343 342 0 67
def base : List Nat := [7, 25, 98, 386, 33, 65, 129, 257, 513, 1025, 10, 18, 514, 1026, 12, 20, 36, 68, 132, 260, 516, 1028, 40, 72, 136, 264, 520, 1032, 48, 80, 144, 272, 528, 1040, 160, 288, 544, 1056, 192, 320, 576, 1088, 640, 1152, 768, 1280, 1536]
def edges : List Nat := [33, 65, 129, 257, 513, 10, 18, 514, 12, 20, 36, 68, 132, 260, 516, 40, 72, 136, 264, 520, 48, 80, 144, 272, 528, 160, 288, 544, 192, 320, 576, 640, 768]
def palette (e : Nat) : Tint := (if e < 544 then (if e < 132 then (if e < 40 then (if e < 20 then (if e < 12 then (if e < 10 then c0 else c10) else (if e < 18 then c14 else c11)) else (if e < 33 then (if e < 25 then c15 else c1) else (if e < 36 then c4 else c16))) else (if e < 72 then (if e < 65 then (if e < 48 then c22 else c28) else (if e < 68 then c5 else c17)) else (if e < 98 then (if e < 80 then c23 else c29) else (if e < 129 then c2 else c6)))) else (if e < 272 then (if e < 192 then (if e < 144 then (if e < 136 then c18 else c24) else (if e < 160 then c30 else c34)) else (if e < 260 then (if e < 257 then c38 else c7) else (if e < 264 then c19 else c25))) else (if e < 513 then (if e < 320 then (if e < 288 then c31 else c35) else (if e < 386 then c39 else c3)) else (if e < 516 then (if e < 514 then c8 else c12) else (if e < 520 then c20 else (if e < 528 then c26 else c32)))))) else (if e < 2056 then (if e < 1040 then (if e < 1025 then (if e < 640 then (if e < 576 then c36 else c40) else (if e < 768 then c42 else c44)) else (if e < 1028 then (if e < 1026 then c9 else c13) else (if e < 1032 then c21 else c27))) else (if e < 1280 then (if e < 1088 then (if e < 1056 then c33 else c37) else (if e < 1152 then c41 else c43)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 342) := by decide +kernel
theorem ok4 : rect 342 (masksFor 342 palette edges 4) (masksFor 342 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid4 : Cleared 4 2 base edges := clear palette ok4 spots
theorem ok3 : rect 342 (masksFor 342 palette edges 3) (masksFor 342 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid3 : Cleared 3 2 base edges := clear palette ok3 spots
end EFL13M33Three.Cross.Grid.Dual11
