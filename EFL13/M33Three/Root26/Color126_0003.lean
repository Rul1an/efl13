module
public import EFL13.M33Three.Root26.Color126Table
public import EFL13.M33Three.Root26.Color126_0000
public import EFL13.M33Three.Root26.Color126_0001
public import EFL13.M33Three.Root26.Color126_0002
@[expose] public section

namespace EFLM33Root26
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color126node71 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffdfffffafffe751ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 123 (by decide) inv
  · have h : 0x3ffffdfffffafffe751ffffffffffffff &&& row width126 keeps126 123 =
        0x38f0fdffff7affde7017bfffffffeffff := by decide +kernel
    rw [h]
    exact color126node41 F lin
  · have h : drop 0x3ffffdfffffafffe751ffffffffffffff 123 = 0x3f7ffdfffffafffe751ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node70 F lin

theorem color126node72 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffafffe751ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 109 (by decide) inv
  · have h : 0x3ffffffffffafffe751ffffffffffffff &&& row width126 keeps126 109 =
        0x3fffe3c3f7fafdfe451fef7ffffefffff := by decide +kernel
    rw [h]
    exact color126node40 F lin
  · have h : drop 0x3ffffffffffafffe751ffffffffffffff 109 = 0x3ffffdfffffafffe751ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node71 F lin

theorem color126node73 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffefffe751ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 86 (by decide) inv
  · have h : 0x3ffffffffffefffe751ffffffffffffff &&& row width126 keeps126 86 =
        0x3ffbffedb334fffe511ffffb7fffff7ff := by decide +kernel
    rw [h]
    exact color126node39 F lin
  · have h : drop 0x3ffffffffffefffe751ffffffffffffff 86 = 0x3ffffffffffafffe751ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node72 F lin

theorem color126node74 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffefffef51ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 67 (by decide) inv
  · have h : 0x3ffffffffffefffef51ffffffffffffff &&& row width126 keeps126 67 =
        0x3ffdfff7fffcb554a51ffffffd7fffbff := by decide +kernel
    rw [h]
    exact color126node38 F lin
  · have h : drop 0x3ffffffffffefffef51ffffffffffffff 67 = 0x3ffffffffffefffe751ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node73 F lin

theorem color126node75 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffefffefd1ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 63 (by decide) inv
  · have h : 0x3ffffffffffefffefd1ffffffffffffff &&& row width126 keeps126 63 =
        0x3ffef9fbe7fef9fe8c1ffffffffcffdff := by decide +kernel
    rw [h]
    exact color126node37 F lin
  · have h : drop 0x3ffffffffffefffefd1ffffffffffffff 63 = 0x3ffffffffffefffef51ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node74 F lin

theorem color126node76 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffefffeff1ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 61 (by decide) inv
  · have h : 0x3ffffffffffefffeff1ffffffffffffff &&& row width126 keeps126 61 =
        0x3d7dfff7fd7cff5e6a1fffffffffafbff := by decide +kernel
    rw [h]
    exact color126node34 F lin
  · have h : drop 0x3ffffffffffefffeff1ffffffffffffff 61 = 0x3ffffffffffefffefd1ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node75 F lin

theorem color126node77 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffefffeff9ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 59 (by decide) inv
  · have h : 0x3ffffffffffefffeff9ffffffffffffff &&& row width126 keeps126 59 =
        0x3fb3fecfffb2ffecdb9ffffffffff67ff := by decide +kernel
    rw [h]
    exact color126node29 F lin
  · have h : drop 0x3ffffffffffefffeff9ffffffffffffff 59 = 0x3ffffffffffefffeff1ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node76 F lin

theorem color126node78 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffffffeff9ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 84 (by decide) inv
  · have h : 0x3ffffffffffffffeff9ffffffffffffff &&& row width126 keeps126 84 =
        0x3ffefffb6661fffeb69ffffe7fffffdff := by decide +kernel
    rw [h]
    exact color126node24 F lin
  · have h : drop 0x3ffffffffffffffeff9ffffffffffffff 84 = 0x3ffffffffffefffeff9ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node77 F lin

theorem color126node79 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3fffffffffffffffff9ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 68 (by decide) inv
  · have h : 0x3fffffffffffffffff9ffffffffffffff &&& row width126 keeps126 68 =
        0x3ffbffeffffb6ccd1b1ffffffb7fff7ff := by decide +kernel
    rw [h]
    exact color126node19 F lin
  · have h : drop 0x3fffffffffffffffff9ffffffffffffff 68 = 0x3ffffffffffffffeff9ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node78 F lin

theorem color126node80 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3fffffffffffffffffdffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 58 (by decide) inv
  · have h : 0x3fffffffffffffffffdffffffffffffff &&& row width126 keeps126 58 =
        0x3fd5ff57ffd5fff56d5ffffffffffabff := by decide +kernel
    rw [h]
    exact color126node14 F lin
  · have h : drop 0x3fffffffffffffffffdffffffffffffff 58 = 0x3fffffffffffffffff9ffffffffffffff := by decide +kernel
    rw [h]
    exact color126node79 F lin

theorem color126node81 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active126 0x3ffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab126 57 (by decide) inv
  · have h : 0x3ffffffffffffffffffffffffffffffff &&& row width126 keeps126 57 =
        0x3fe6ff9bffe6fff9b63ffffffffffcdff := by decide +kernel
    rw [h]
    exact color126node7 F lin
  · have h : drop 0x3ffffffffffffffffffffffffffffffff 57 = 0x3fffffffffffffffffdffffffffffffff := by decide +kernel
    rw [h]
    exact color126node80 F lin

end EFLM33Root26
