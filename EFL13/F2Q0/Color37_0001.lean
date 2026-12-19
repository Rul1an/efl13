module
public import EFL13.F2Q0.Color37Table
public import EFL13.F2Q0.Color37_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color37node30 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fafdfdfd6fddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 109 (by decide) inv
  · have h : 0x3fafdfdfd6fddff77ffffffffffffffff &&& row width37 keeps37 109 =
        0x2fabda02d6f9dfd77bd7ffffffdffffff := by decide +kernel
    rw [h]
    exact color37node14 F lin
  · have h : drop 0x3fafdfdfd6fddff77ffffffffffffffff 109 = 0x3fafdddfd6fddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node29 F lin

theorem color37node31 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fafdfdfdefddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 95 (by decide) inv
  · have h : 0x3fafdfdfdefddff77ffffffffffffffff &&& row width37 keeps37 95 =
        0x2fabdfdfc809ddd76ffff6ffbffffffff := by decide +kernel
    rw [h]
    exact color37node13 F lin
  · have h : drop 0x3fafdfdfdefddff77ffffffffffffffff 95 = 0x3fafdfdfd6fddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node30 F lin

theorem color37node32 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fafdfdfdeffdff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 85 (by decide) inv
  · have h : 0x3fafdfdfdeffdff77ffffffffffffffff &&& row width37 keeps37 85 =
        0x37afdedfdaf206e77dfffb7fffeffffff := by decide +kernel
    rw [h]
    exact color37node12 F lin
  · have h : drop 0x3fafdfdfdeffdff77ffffffffffffffff 85 = 0x3fafdfdfdefddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node31 F lin

theorem color37node33 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fafdfdfdeffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 71 (by decide) inv
  · have h : 0x3fafdfdfdeffdfff7ffffffffffffffff &&& row width37 keeps37 71 =
        0x3faedf5fdcfedf8836fffffeeff7fffff := by decide +kernel
    rw [h]
    exact color37node11 F lin
  · have h : drop 0x3fafdfdfdeffdfff7ffffffffffffffff 71 = 0x3fafdfdfdeffdff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node32 F lin

theorem color37node34 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefdfdfdeffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 122 (by decide) inv
  · have h : 0x3fefdfdfdeffdfff7ffffffffffffffff &&& row width37 keeps37 122 =
        0x4fcfd79edfcbff7f7fdffbfffffffff := by decide +kernel
    rw [h]
    exact color37node10 F lin
  · have h : drop 0x3fefdfdfdeffdfff7ffffffffffffffff 122 = 0x3fafdfdfdeffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node33 F lin

theorem color37node35 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefffdfdeffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 113 (by decide) inv
  · have h : 0x3fefffdfdeffdfff7ffffffffffffffff &&& row width37 keeps37 113 =
        0x3f6027cf5ebfdffe5fbfbffffdfffffff := by decide +kernel
    rw [h]
    exact color37node9 F lin
  · have h : drop 0x3fefffdfdeffdfff7ffffffffffffffff 113 = 0x3fefdfdfdeffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node34 F lin

theorem color37node36 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefffffdeffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 105 (by decide) inv
  · have h : 0x3fefffffdeffdfff7ffffffffffffffff &&& row width37 keeps37 105 =
        0x3eefb822deff9ffd7edf7ffffffdfffff := by decide +kernel
    rw [h]
    exact color37node8 F lin
  · have h : drop 0x3fefffffdeffdfff7ffffffffffffffff 105 = 0x3fefffdfdeffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node35 F lin

theorem color37node37 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefffffdfffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 92 (by decide) inv
  · have h : 0x3fefffffdfffdfff7ffffffffffffffff &&& row width37 keeps37 92 =
        0x3def7fffc10f5dfb77fff7dff7fffffff := by decide +kernel
    rw [h]
    exact color37node7 F lin
  · have h : drop 0x3fefffffdfffdfff7ffffffffffffffff 92 = 0x3fefffffdeffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node36 F lin

theorem color37node38 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefffffdfffffff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 81 (by decide) inv
  · have h : 0x3fefffffdfffffff7ffffffffffffffff &&& row width37 keeps37 81 =
        0x3f6fffefdfb0277e7bfffbf7fffefffff := by decide +kernel
    rw [h]
    exact color37node6 F lin
  · have h : drop 0x3fefffffdfffffff7ffffffffffffffff 81 = 0x3fefffffdfffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node37 F lin

theorem color37node39 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0x3fefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 67 (by decide) inv
  · have h : 0x3fefffffdffffffffffffffffffffffff &&& row width37 keeps37 67 =
        0x3fefeff7dfdfef80adfffffefeff7ffff := by decide +kernel
    rw [h]
    exact color37node5 F lin
  · have h : drop 0x3fefffffdffffffffffffffffffffffff 67 = 0x3fefffffdfffffff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node38 F lin

theorem color37node40 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0xbfefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 131 (by decide) inv
  · have h : 0xbfefffffdffffffffffffffffffffffff &&& row width37 keeps37 131 =
        0x800007ffc00fffffff3ff7fffffffffff := by decide +kernel
    rw [h]
    exact color37node4 F lin
  · have h : drop 0xbfefffffdffffffffffffffffffffffff 131 = 0x3fefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node39 F lin

theorem color37node41 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0xffefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 130 (by decide) inv
  · have h : 0xffefffffdffffffffffffffffffffffff &&& row width37 keeps37 130 =
        0x400ff803dff007ffff5ffbfffffffffff := by decide +kernel
    rw [h]
    exact color37node3 F lin
  · have h : drop 0xffefffffdffffffffffffffffffffffff 130 = 0xbfefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node40 F lin

theorem color37node42 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0xffffffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 120 (by decide) inv
  · have h : 0xffffffffdffffffffffffffffffffffff &&& row width37 keeps37 120 =
        0x3ff00003dfffff803f9ffffefffffffff := by decide +kernel
    rw [h]
    exact color37node2 F lin
  · have h : drop 0xffffffffdffffffffffffffffffffffff 120 = 0xffefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node41 F lin

theorem color37node43 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active37 0xfffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab37 97 (by decide) inv
  · have h : 0xfffffffffffffffffffffffffffffffff &&& row width37 keeps37 97 =
        0x3fefffffe00007803ffff3fefffffffff := by decide +kernel
    rw [h]
    exact color37node1 F lin
  · have h : drop 0xfffffffffffffffffffffffffffffffff 97 = 0xffffffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color37node42 F lin

end EFLF2Q0
