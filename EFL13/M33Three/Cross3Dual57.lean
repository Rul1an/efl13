module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData57
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Dual57
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 57 391 391 0 67
def base : List Nat := [1027, 1036, 1072, 193, 5, 9, 17, 33, 257, 513, 6, 10, 18, 34, 66, 130, 258, 514, 20, 36, 68, 132, 260, 516, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 96, 160, 288, 544, 320, 576, 1088, 384, 640, 1152, 768, 1280, 1536]
def edges : List Nat := [5, 9, 17, 33, 257, 513, 6, 10, 18, 34, 66, 130, 258, 514, 20, 36, 68, 132, 260, 516, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 96, 160, 288, 544, 320, 576, 384, 640, 768]
def palette (e : Nat) : Tint := (if e < 516 then (if e < 96 then (if e < 33 then (if e < 17 then (if e < 9 then (if e < 6 then c4 else c10) else (if e < 10 then c5 else c11)) else (if e < 20 then (if e < 18 then c6 else c12) else (if e < 24 then c18 else c24))) else (if e < 66 then (if e < 36 then (if e < 34 then c7 else c13) else (if e < 40 then c19 else c25)) else (if e < 72 then (if e < 68 then c14 else c20) else (if e < 80 then c26 else c30)))) else (if e < 258 then (if e < 144 then (if e < 132 then (if e < 130 then c34 else c15) else (if e < 136 then c21 else c27)) else (if e < 193 then (if e < 160 then c31 else c35) else (if e < 257 then c3 else c8))) else (if e < 288 then (if e < 264 then (if e < 260 then c16 else c22) else (if e < 272 then c28 else c32)) else (if e < 384 then (if e < 320 then c36 else c38) else (if e < 513 then c41 else (if e < 514 then c9 else c17)))))) else (if e < 2056 then (if e < 1036 then (if e < 576 then (if e < 528 then (if e < 520 then c23 else c29) else (if e < 544 then c33 else c37)) else (if e < 768 then (if e < 640 then c39 else c42) else (if e < 1027 then c44 else c0))) else (if e < 1280 then (if e < 1088 then (if e < 1072 then c1 else c2) else (if e < 1152 then c40 else c43)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 391) := by decide +kernel
theorem ok4 : rect 391 (masksFor 391 palette edges 4) (masksFor 391 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid4 : Cleared 4 2 base edges := clear palette ok4 spots
theorem ok3 : rect 391 (masksFor 391 palette edges 3) (masksFor 391 palette edges 2) := Quick.rect_quick (by decide +kernel)
theorem valid3 : Cleared 3 2 base edges := clear palette ok3 spots
end EFL13M33Three.Cross.Grid.Dual57
