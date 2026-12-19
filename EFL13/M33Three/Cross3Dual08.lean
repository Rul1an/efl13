module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData08
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Dual08
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 8 358 358 0 67
def base : List Nat := [19, 37, 74, 140, 9, 65, 129, 257, 513, 1025, 6, 34, 130, 258, 514, 1026, 20, 68, 260, 516, 1028, 24, 40, 264, 520, 1032, 48, 80, 144, 272, 528, 1040, 96, 160, 288, 544, 1056, 192, 320, 576, 1088, 384, 640, 1152, 768, 1280, 1536]
def edges : List Nat := [9, 65, 129, 257, 513, 6, 34, 130, 258, 514, 20, 68, 260, 516, 24, 40, 264, 520, 48, 80, 144, 272, 528, 96, 160, 288, 544, 192, 320, 576, 384, 640, 768]
def palette (e : Nat) : Tint := (if e < 544 then (if e < 140 then (if e < 48 then (if e < 24 then (if e < 19 then (if e < 9 then c10 else c4) else (if e < 20 then c0 else c16)) else (if e < 37 then (if e < 34 then c21 else c11) else (if e < 40 then c1 else c22))) else (if e < 80 then (if e < 68 then (if e < 65 then c26 else c5) else (if e < 74 then c17 else c2)) else (if e < 129 then (if e < 96 then c27 else c32) else (if e < 130 then c6 else c12)))) else (if e < 272 then (if e < 257 then (if e < 160 then (if e < 144 then c3 else c28) else (if e < 192 then c33 else c37)) else (if e < 260 then (if e < 258 then c7 else c13) else (if e < 264 then c18 else c23))) else (if e < 513 then (if e < 320 then (if e < 288 then c29 else c34) else (if e < 384 then c38 else c41)) else (if e < 516 then (if e < 514 then c8 else c14) else (if e < 520 then c19 else (if e < 528 then c24 else c30)))))) else (if e < 2056 then (if e < 1040 then (if e < 1025 then (if e < 640 then (if e < 576 then c35 else c39) else (if e < 768 then c42 else c44)) else (if e < 1028 then (if e < 1026 then c9 else c15) else (if e < 1032 then c20 else c25))) else (if e < 1280 then (if e < 1088 then (if e < 1056 then c31 else c36) else (if e < 1152 then c40 else c43)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 358) := by decide +kernel
theorem ok4 : rect 358 (masksFor 358 palette edges 4) (masksFor 358 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid4 : Cleared 4 2 base edges := clear palette ok4 spots
theorem ok3 : rect 358 (masksFor 358 palette edges 3) (masksFor 358 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid3 : Cleared 3 2 base edges := clear palette ok3 spots
end EFL13M33Three.Cross.Grid.Dual08
