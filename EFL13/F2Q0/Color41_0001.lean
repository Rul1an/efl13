module
public import EFL13.F2Q0.Color41Table
public import EFL13.F2Q0.Color41_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color41node31 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fafdfdfdeffdffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 72 (by decide) inv
  · have h : 0x3fafdfdfdeffdffefffffffffffffffff &&& row width41 keeps41 72 =
        0x3faedf5fdcfedf1076fffffeeff7fffff := by decide +kernel
    rw [h]
    exact color41node11 F lin
  · have h : drop 0x3fafdfdfdeffdffefffffffffffffffff 72 = 0x3fafdfdfdeffdfeefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node30 F lin

theorem color41node32 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefdfdfdeffdffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 122 (by decide) inv
  · have h : 0x3fefdfdfdeffdffefffffffffffffffff &&& row width41 keeps41 122 =
        0x4fcfd79edfcbfeff7fdffbfffffffff := by decide +kernel
    rw [h]
    exact color41node10 F lin
  · have h : drop 0x3fefdfdfdeffdffefffffffffffffffff 122 = 0x3fafdfdfdeffdffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node31 F lin

theorem color41node33 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefffdfdeffdffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 113 (by decide) inv
  · have h : 0x3fefffdfdeffdffefffffffffffffffff &&& row width41 keeps41 113 =
        0x3f6027cf5ebfdffcbfbfbffffdfffffff := by decide +kernel
    rw [h]
    exact color41node9 F lin
  · have h : drop 0x3fefffdfdeffdffefffffffffffffffff 113 = 0x3fefdfdfdeffdffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node32 F lin

theorem color41node34 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefffffdeffdffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 105 (by decide) inv
  · have h : 0x3fefffffdeffdffefffffffffffffffff &&& row width41 keeps41 105 =
        0x3eefb822deff9ffafedf7ffffffdfffff := by decide +kernel
    rw [h]
    exact color41node8 F lin
  · have h : drop 0x3fefffffdeffdffefffffffffffffffff 105 = 0x3fefffdfdeffdffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node33 F lin

theorem color41node35 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefffffdfffdffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 92 (by decide) inv
  · have h : 0x3fefffffdfffdffefffffffffffffffff &&& row width41 keeps41 92 =
        0x3def7fffc10f5df6f7fff7dff7fffffff := by decide +kernel
    rw [h]
    exact color41node7 F lin
  · have h : drop 0x3fefffffdfffdffefffffffffffffffff 92 = 0x3fefffffdeffdffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node34 F lin

theorem color41node36 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefffffdffffffefffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 81 (by decide) inv
  · have h : 0x3fefffffdffffffefffffffffffffffff &&& row width41 keeps41 81 =
        0x3f6fffefdfb026fcfbfffbf7fffefffff := by decide +kernel
    rw [h]
    exact color41node6 F lin
  · have h : drop 0x3fefffffdffffffefffffffffffffffff 81 = 0x3fefffffdfffdffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node35 F lin

theorem color41node37 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0x3fefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 68 (by decide) inv
  · have h : 0x3fefffffdffffffffffffffffffffffff &&& row width41 keeps41 68 =
        0x3fefeff7dfdfef015dfffffefeff7ffff := by decide +kernel
    rw [h]
    exact color41node5 F lin
  · have h : drop 0x3fefffffdffffffffffffffffffffffff 68 = 0x3fefffffdffffffefffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node36 F lin

theorem color41node38 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0xbfefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 131 (by decide) inv
  · have h : 0xbfefffffdffffffffffffffffffffffff &&& row width41 keeps41 131 =
        0x800007ffc00fffffff3ff7fffffffffff := by decide +kernel
    rw [h]
    exact color41node4 F lin
  · have h : drop 0xbfefffffdffffffffffffffffffffffff 131 = 0x3fefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node37 F lin

theorem color41node39 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0xffefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 130 (by decide) inv
  · have h : 0xffefffffdffffffffffffffffffffffff &&& row width41 keeps41 130 =
        0x400ff803dff007ffff5ffbfffffffffff := by decide +kernel
    rw [h]
    exact color41node3 F lin
  · have h : drop 0xffefffffdffffffffffffffffffffffff 130 = 0xbfefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node38 F lin

theorem color41node40 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0xffffffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 120 (by decide) inv
  · have h : 0xffffffffdffffffffffffffffffffffff &&& row width41 keeps41 120 =
        0x3ff00003dfffff007f9ffffefffffffff := by decide +kernel
    rw [h]
    exact color41node2 F lin
  · have h : drop 0xffffffffdffffffffffffffffffffffff 120 = 0xffefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node39 F lin

theorem color41node41 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active41 0xfffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab41 97 (by decide) inv
  · have h : 0xfffffffffffffffffffffffffffffffff &&& row width41 keeps41 97 =
        0x3fefffffe00007007ffff3fefffffffff := by decide +kernel
    rw [h]
    exact color41node1 F lin
  · have h : drop 0xfffffffffffffffffffffffffffffffff 97 = 0xffffffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color41node40 F lin

end EFLF2Q0
