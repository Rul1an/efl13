module
public import EFL13.M33Three.Root31.Color131Table
public import EFL13.M33Three.Root31.Color131_0000
public import EFL13.M33Three.Root31.Color131_0001
@[expose] public section

namespace EFLM33Root31
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color131node36 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7ffffffdffefffee777fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 113 (by decide) inv
  · have h : 0x7ffffffdffefffee777fffffffffffff &&& row width131 keeps131 113 =
        0x5552fff9ffe7ffec367afffffffffdff := by decide +kernel
    rw [h]
    exact color131node10 F lin
  · have h : drop 0x7ffffffdffefffee777fffffffffffff 113 = 0x7ffdfffdffefffee777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node35 F lin

theorem color131node37 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7fffffffffefffee777fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 97 (by decide) inv
  · have h : 0x7fffffffffefffee777fffffffffffff &&& row width131 keeps131 97 =
        0x7ffeccc3ffebffe6537ff9fffffffeff := by decide +kernel
    rw [h]
    exact color131node9 F lin
  · have h : drop 0x7fffffffffefffee777fffffffffffff 97 = 0x7ffffffdffefffee777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node36 F lin

theorem color131node38 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7fffffffffffffee777fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 84 (by decide) inv
  · have h : 0x7fffffffffffffee777fffffffffffff &&& row width131 keeps131 84 =
        0x7ffbfff6ccd3ffca657fffdbfffffbff := by decide +kernel
    rw [h]
    exact color131node8 F lin
  · have h : drop 0x7fffffffffffffee777fffffffffffff 84 = 0x7fffffffffefffee777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node37 F lin

theorem color131node39 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7ffffffffffffffe777fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 68 (by decide) inv
  · have h : 0x7ffffffffffffffe777fffffffffffff &&& row width131 keeps131 68 =
        0x7ffdfffbfff6aa94367fffffd7fffdff := by decide +kernel
    rw [h]
    exact color131node7 F lin
  · have h : drop 0x7ffffffffffffffe777fffffffffffff 68 = 0x7fffffffffffffee777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node38 F lin

theorem color131node40 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7fffffffffffffff777fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 64 (by decide) inv
  · have h : 0x7fffffffffffffff777fffffffffffff &&& row width131 keeps131 64 =
        0x7ffecffd9ffb3ff1537ffffffe7ffeff := by decide +kernel
    rw [h]
    exact color131node6 F lin
  · have h : drop 0x7fffffffffffffff777fffffffffffff 64 = 0x7ffffffffffffffe777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node39 F lin

theorem color131node41 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7ffffffffffffffff77fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 63 (by decide) inv
  · have h : 0x7ffffffffffffffff77fffffffffffff &&& row width131 keeps131 63 =
        0x37fbfff7edefdbdb857fffffffb7fbff := by decide +kernel
    rw [h]
    exact color131node5 F lin
  · have h : drop 0x7ffffffffffffffff77fffffffffffff 63 = 0x7fffffffffffffff777fffffffffffff := by decide +kernel
    rw [h]
    exact color131node40 F lin

theorem color131node42 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7fffffffffffffffff7fffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 59 (by decide) inv
  · have h : 0x7fffffffffffffffff7fffffffffffff &&& row width131 keeps131 59 =
        0x7d7dfafbfff7feadaa7ffffffffd7dff := by decide +kernel
    rw [h]
    exact color131node4 F lin
  · have h : drop 0x7fffffffffffffffff7fffffffffffff 59 = 0x7ffffffffffffffff77fffffffffffff := by decide +kernel
    rw [h]
    exact color131node41 F lin

theorem color131node43 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active131 0x7fffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab131 55 (by decide) inv
  · have h : 0x7fffffffffffffffffffffffffffffff &&& row width131 keeps131 55 =
        0x7fe6ffcdff9bfff6d8ffffffffffe6ff := by decide +kernel
    rw [h]
    exact color131node3 F lin
  · have h : drop 0x7fffffffffffffffffffffffffffffff 55 = 0x7fffffffffffffffff7fffffffffffff := by decide +kernel
    rw [h]
    exact color131node42 F lin

end EFLM33Root31
