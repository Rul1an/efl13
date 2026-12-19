module
public import EFL13.M33Three.Root25.Color125Table
public import EFL13.M33Three.Root25.Color125_0000
public import EFL13.M33Three.Root25.Color125_0001
public import EFL13.M33Three.Root25.Color125_0002
public import EFL13.M33Three.Root25.Color125_0003
public import EFL13.M33Three.Root25.Color125_0004
public import EFL13.M33Three.Root25.Color125_0005
public import EFL13.M33Three.Root25.Color125_0006
public import EFL13.M33Three.Root25.Color125_0007
public import EFL13.M33Three.Root25.Color125_0008
@[expose] public section

namespace EFLM33Root25
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem color125node275 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffeffffffe3fffc5c07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 111 (by decide) inv
  · have h : 0x77ffeffffffe3fffc5c07ffffffffffffff &&& row width125 keeps125 111 =
        0x77fb6669fffe3fffc1407fedfffffffefff := by decide +kernel
    rw [h]
    exact color125node239 F lin
  · have h : drop 0x77ffeffffffe3fffc5c07ffffffffffffff 111 = 0x77ffeff7fffe3fffc5c07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node274 F lin

theorem color125node276 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffeffffffe3fffc7c07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 69 (by decide) inv
  · have h : 0x77ffeffffffe3fffc7c07ffffffffffffff &&& row width125 keeps125 69 =
        0x77fdaffb5ffe2bffc2807fffffff5fff7ff := by decide +kernel
    rw [h]
    exact color125node234 F lin
  · have h : drop 0x77ffeffffffe3fffc7c07ffffffffffffff 69 = 0x77ffeffffffe3fffc5c07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node275 F lin

theorem color125node277 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffeffffffe3fffc7e07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 65 (by decide) inv
  · have h : 0x77ffeffffffe3fffc7e07ffffffffffffff &&& row width125 keeps125 65 =
        0x67feeffdf9fe3f3fc6207ffffffff9ffbff := by decide +kernel
    rw [h]
    exact color125node227 F lin
  · have h : drop 0x77ffeffffffe3fffc7e07ffffffffffffff 65 = 0x77ffeffffffe3fffc7c07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node276 F lin

theorem color125node278 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffefffffff3fffc7e07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 92 (by decide) inv
  · have h : 0x77ffefffffff3fffc7e07ffffffffffffff &&& row width125 keeps125 92 =
        0x77fbeff6cccd3fffc3607fffedfffffefff := by decide +kernel
    rw [h]
    exact color125node216 F lin
  · have h : drop 0x77ffefffffff3fffc7e07ffffffffffffff 92 = 0x77ffeffffffe3fffc7e07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node277 F lin

theorem color125node279 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffefffffff3fffd7e07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 72 (by decide) inv
  · have h : 0x77ffefffffff3fffd7e07ffffffffffffff &&& row width125 keeps125 72 =
        0x77fdeffbffff2aaa95a07ffffff5ffff7ff := by decide +kernel
    rw [h]
    exact color125node209 F lin
  · have h : drop 0x77ffefffffff3fffd7e07ffffffffffffff 72 = 0x77ffefffffff3fffc7e07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node278 F lin

theorem color125node280 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x77ffefffffff3fffd7e47ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 62 (by decide) inv
  · have h : 0x77ffefffffff3fffd7e47ffffffffffffff &&& row width125 keeps125 62 =
        0x767eecfdff9f3ff3d6c47fffffffff9fbff := by decide +kernel
    rw [h]
    exact color125node198 F lin
  · have h : drop 0x77ffefffffff3fffd7e47ffffffffffffff 62 = 0x77ffefffffff3fffd7e07ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node279 F lin

theorem color125node281 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffefffffff3fffd7e47ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 135 (by decide) inv
  · have h : 0x7fffefffffff3fffd7e47ffffffffffffff &&& row width125 keeps125 135 =
        0xf70effffdff3fbfd7043efffffffdfffff := by decide +kernel
    rw [h]
    exact color125node187 F lin
  · have h : drop 0x7fffefffffff3fffd7e47ffffffffffffff 135 = 0x77ffefffffff3fffd7e47ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node280 F lin

theorem color125node282 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffff3fffd7e47ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 120 (by decide) inv
  · have h : 0x7fffffffffff3fffd7e47ffffffffffffff &&& row width125 keeps125 120 =
        0x7fff1ee1dfff3bffd0e47f7dffffdffffff := by decide +kernel
    rw [h]
    exact color125node174 F lin
  · have h : drop 0x7fffffffffff3fffd7e47ffffffffffffff 120 = 0x7fffefffffff3fffd7e47ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node281 F lin

theorem color125node283 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffff3fffd7e67ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 61 (by decide) inv
  · have h : 0x7fffffffffff3fffd7e67ffffffffffffff &&& row width125 keeps125 61 =
        0x7fb3ff67ffec3ffd93667fffffffffecfff := by decide +kernel
    rw [h]
    exact color125node161 F lin
  · have h : drop 0x7fffffffffff3fffd7e67ffffffffffffff 61 = 0x7fffffffffff3fffd7e47ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node282 F lin

theorem color125node284 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffbfffd7e67ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 91 (by decide) inv
  · have h : 0x7fffffffffffbfffd7e67ffffffffffffff &&& row width125 keeps125 91 =
        0x7ffdfffb5554bfffc5a67ffff5ffffff7ff := by decide +kernel
    rw [h]
    exact color125node146 F lin
  · have h : drop 0x7fffffffffffbfffd7e67ffffffffffffff 91 = 0x7fffffffffff3fffd7e67ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node283 F lin

theorem color125node285 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffbfffdfe67ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 71 (by decide) inv
  · have h : 0x7fffffffffffbfffdfe67ffffffffffffff &&& row width125 keeps125 71 =
        0x7ffefffdffffb3330ec27ffffff9ffffbff := by decide +kernel
    rw [h]
    exact color125node131 F lin
  · have h : drop 0x7fffffffffffbfffdfe67ffffffffffffff 71 = 0x7fffffffffffbfffd7e67ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node284 F lin

theorem color125node286 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffbfffdff67ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 64 (by decide) inv
  · have h : 0x7fffffffffffbfffdff67ffffffffffffff &&& row width125 keeps125 64 =
        0x7b7bf6f7fedebfdbdb707ffffffffedefff := by decide +kernel
    rw [h]
    exact color125node114 F lin
  · have h : drop 0x7fffffffffffbfffdff67ffffffffffffff 64 = 0x7fffffffffffbfffdfe67ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node285 F lin

theorem color125node287 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffbfffdff77ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 60 (by decide) inv
  · have h : 0x7fffffffffffbfffdff77ffffffffffffff &&& row width125 keeps125 60 =
        0x7fd5ffabfff53ffe8db57ffffffffff57ff := by decide +kernel
    rw [h]
    exact color125node97 F lin
  · have h : drop 0x7fffffffffffbfffdff77ffffffffffffff 60 = 0x7fffffffffffbfffdff67ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node286 F lin

theorem color125node288 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffffffdff77ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 90 (by decide) inv
  · have h : 0x7fffffffffffffffdff77ffffffffffffff &&& row width125 keeps125 90 =
        0x7ffefffd99987fffd6d37ffff9ffffffbff := by decide +kernel
    rw [h]
    exact color125node78 F lin
  · have h : drop 0x7fffffffffffffffdff77ffffffffffffff 90 = 0x7fffffffffffbfffdff77ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node287 F lin

theorem color125node289 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7ffffffffffffffffff77ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 73 (by decide) inv
  · have h : 0x7ffffffffffffffffff77ffffffffffffff &&& row width125 keeps125 73 =
        0x7ffbfff7fffed999a3657fffffedfffefff := by decide +kernel
    rw [h]
    exact color125node61 F lin
  · have h : drop 0x7ffffffffffffffffff77ffffffffffffff 73 = 0x7fffffffffffffffdff77ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node288 F lin

theorem color125node290 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7fffffffffffffffffff7ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 63 (by decide) inv
  · have h : 0x7fffffffffffffffffff7ffffffffffffff &&& row width125 keeps125 63 =
        0x7d7dfafbff5f7febedaa7fffffffff5f7ff := by decide +kernel
    rw [h]
    exact color125node44 F lin
  · have h : drop 0x7fffffffffffffffffff7ffffffffffffff 63 = 0x7ffffffffffffffffff77ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node289 F lin

theorem color125node291 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active125 0x7ffffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab125 59 (by decide) inv
  · have h : 0x7ffffffffffffffffffffffffffffffffff &&& row width125 keeps125 59 =
        0x7fe6ffcdfff9bfff36d8fffffffffff9bff := by decide +kernel
    rw [h]
    exact color125node25 F lin
  · have h : drop 0x7ffffffffffffffffffffffffffffffffff 59 = 0x7fffffffffffffffffff7ffffffffffffff := by decide +kernel
    rw [h]
    exact color125node290 F lin

end EFLM33Root25
