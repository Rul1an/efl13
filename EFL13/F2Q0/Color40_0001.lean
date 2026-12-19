module
public import EFL13.F2Q0.Color40Table
public import EFL13.F2Q0.Color40_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color40node27 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3b6d7ddfcf7deff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 83 (by decide) inv
  · have h : 0x3b6d7ddfcf7deff6fffffffffffffffff &&& row width40 keeps40 83 =
        0x396d7d9fce7086f2fffffbdffffbfffff := by decide +kernel
    rw [h]
    exact color40node17 F lin
  · have h : drop 0x3b6d7ddfcf7deff6fffffffffffffffff 83 = 0x3b6d7ddfcf7d6ff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node26 F lin

theorem color40node28 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6d7ddfcf7deff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 126 (by decide) inv
  · have h : 0x3f6d7ddfcf7deff6fffffffffffffffff &&& row width40 keeps40 126 =
        0x40c7d5f8d7cef76ff7dffbffffffffff := by decide +kernel
    rw [h]
    exact color40node16 F lin
  · have h : drop 0x3f6d7ddfcf7deff6fffffffffffffffff 126 = 0x3b6d7ddfcf7deff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node27 F lin

theorem color40node29 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6f7ddfcf7deff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 117 (by decide) inv
  · have h : 0x3f6f7ddfcf7deff6fffffffffffffffff &&& row width40 keeps40 117 =
        0x376204df4b7defe6efbbffffdffffffff := by decide +kernel
    rw [h]
    exact color40node15 F lin
  · have h : drop 0x3f6f7ddfcf7deff6fffffffffffffffff 117 = 0x3f6d7ddfcf7deff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node28 F lin

theorem color40node30 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6f7fdfcf7deff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 109 (by decide) inv
  · have h : 0x3f6f7fdfcf7deff6fffffffffffffffff &&& row width40 keeps40 109 =
        0x2f6b7a02cf79efd6fbd7ffffffdffffff := by decide +kernel
    rw [h]
    exact color40node14 F lin
  · have h : drop 0x3f6f7fdfcf7deff6fffffffffffffffff 109 = 0x3f6f7ddfcf7deff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node29 F lin

theorem color40node31 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6f7fdfdf7deff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 96 (by decide) inv
  · have h : 0x3f6f7fdfdf7deff6fffffffffffffffff &&& row width40 keeps40 96 =
        0x1f677fdfd005ebb6dffff5ff7ffffffff := by decide +kernel
    rw [h]
    exact color40node13 F lin
  · have h : drop 0x3f6f7fdfdf7deff6fffffffffffffffff 96 = 0x3f6f7fdfcf7deff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node30 F lin

theorem color40node32 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6f7fdfdf7feff6fffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 85 (by decide) inv
  · have h : 0x3f6f7fdfdf7feff6fffffffffffffffff &&& row width40 keeps40 85 =
        0x376f7edfdb7206e6fdfffb7fffeffffff := by decide +kernel
    rw [h]
    exact color40node12 F lin
  · have h : drop 0x3f6f7fdfdf7feff6fffffffffffffffff 85 = 0x3f6f7fdfdf7deff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node31 F lin

theorem color40node33 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3f6f7fdfdf7feffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 71 (by decide) inv
  · have h : 0x3f6f7fdfdf7feffefffffffffffffffff &&& row width40 keeps40 71 =
        0x3f6e7f5fdd7eef8836fffffeeff7fffff := by decide +kernel
    rw [h]
    exact color40node11 F lin
  · have h : drop 0x3f6f7fdfdf7feffefffffffffffffffff 71 = 0x3f6f7fdfdf7feff6fffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node32 F lin

theorem color40node34 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fef7fdfdf7feffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 123 (by decide) inv
  · have h : 0x3fef7fdfdf7feffefffffffffffffffff &&& row width40 keeps40 123 =
        0x8f5fcf5f3fcf7eff7fbff7fffffffff := by decide +kernel
    rw [h]
    exact color40node10 F lin
  · have h : drop 0x3fef7fdfdf7feffefffffffffffffffff 123 = 0x3f6f7fdfdf7feffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node33 F lin

theorem color40node35 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fefffdfdf7feffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 115 (by decide) inv
  · have h : 0x3fefffdfdf7feffefffffffffffffffff &&& row width40 keeps40 115 =
        0x3de0879dde7feffaf7befffff7fffffff := by decide +kernel
    rw [h]
    exact color40node9 F lin
  · have h : drop 0x3fefffdfdf7feffefffffffffffffffff 115 = 0x3fef7fdfdf7feffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node34 F lin

theorem color40node36 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fefffffdf7feffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 105 (by decide) inv
  · have h : 0x3fefffffdf7feffefffffffffffffffff &&& row width40 keeps40 105 =
        0x3eefb822df7faffcfedf7ffffffdfffff := by decide +kernel
    rw [h]
    exact color40node8 F lin
  · have h : drop 0x3fefffffdf7feffefffffffffffffffff 105 = 0x3fefffdfdf7feffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node35 F lin

theorem color40node37 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fefffffdfffeffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 91 (by decide) inv
  · have h : 0x3fefffffdfffeffefffffffffffffffff &&& row width40 keeps40 91 =
        0x3eefbfffc08fabfceffff7effbfffffff := by decide +kernel
    rw [h]
    exact color40node7 F lin
  · have h : drop 0x3fefffffdfffeffefffffffffffffffff 91 = 0x3fefffffdf7feffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node36 F lin

theorem color40node38 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fefffffdffffffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 80 (by decide) inv
  · have h : 0x3fefffffdffffffefffffffffffffffff &&& row width40 keeps40 80 =
        0x3faffff7dfd015fe7dfffbfbffff7ffff := by decide +kernel
    rw [h]
    exact color40node6 F lin
  · have h : drop 0x3fefffffdffffffefffffffffffffffff 80 = 0x3fefffffdfffeffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node37 F lin

theorem color40node39 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0x3fefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 68 (by decide) inv
  · have h : 0x3fefffffdffffffffffffffffffffffff &&& row width40 keeps40 68 =
        0x3fefdfefdfbfdf811bfffffefdfefffff := by decide +kernel
    rw [h]
    exact color40node5 F lin
  · have h : drop 0x3fefffffdffffffffffffffffffffffff 68 = 0x3fefffffdffffffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node38 F lin

theorem color40node40 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0xbfefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 131 (by decide) inv
  · have h : 0xbfefffffdffffffffffffffffffffffff &&& row width40 keeps40 131 =
        0x800007ffc00fffffff3ff7fffffffffff := by decide +kernel
    rw [h]
    exact color40node4 F lin
  · have h : drop 0xbfefffffdffffffffffffffffffffffff 131 = 0x3fefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node39 F lin

theorem color40node41 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0xffefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 130 (by decide) inv
  · have h : 0xffefffffdffffffffffffffffffffffff &&& row width40 keeps40 130 =
        0x400ff803dff007ffff5ffbfffffffffff := by decide +kernel
    rw [h]
    exact color40node3 F lin
  · have h : drop 0xffefffffdffffffffffffffffffffffff 130 = 0xbfefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node40 F lin

theorem color40node42 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0xffffffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 120 (by decide) inv
  · have h : 0xffffffffdffffffffffffffffffffffff &&& row width40 keeps40 120 =
        0x3ff00003dfffff803f9ffffefffffffff := by decide +kernel
    rw [h]
    exact color40node2 F lin
  · have h : drop 0xffffffffdffffffffffffffffffffffff 120 = 0xffefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node41 F lin

theorem color40node43 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active40 0xfffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab40 97 (by decide) inv
  · have h : 0xfffffffffffffffffffffffffffffffff &&& row width40 keeps40 97 =
        0x3fefffffe00007803ffff3fefffffffff := by decide +kernel
    rw [h]
    exact color40node1 F lin
  · have h : drop 0xfffffffffffffffffffffffffffffffff 97 = 0xffffffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color40node42 F lin

end EFLF2Q0
