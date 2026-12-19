module
public import EFL13.M33Three.Root23.Color123Table
public import EFL13.M33Three.Root23.Color123_0000
public import EFL13.M33Three.Root23.Color123_0001
public import EFL13.M33Three.Root23.Color123_0002
public import EFL13.M33Three.Root23.Color123_0003
public import EFL13.M33Three.Root23.Color123_0004
public import EFL13.M33Three.Root23.Color123_0005
@[expose] public section

namespace EFLM33Root23
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packed123node188 : Nat := 0xca03801900ac02800b0038703a816808c03a01700a00380061007f03c812c066016008803c0102010805902980e403a0170068024401e80ce04d02080c004201b0050804381c406e02501000540261c0040010000303b014806c02900c00380061c0d405e02a012403c0120060010402180d606002800b004e02200d0804081ec0ee06c01a00b405401f10080037818c09403101300640202010406102b80d405e02401180144680d606501600ac02e01400387043012808203100f80680140081007b03b815c0a402d00c002c00c200fc071017009c0440030c063030814c07202a0118040382040de067025806c02c01100788035011806c02500600043021c10805001b809803a00d0048800c80540260050010503c816409a03301400840081c0ea06002f00d00640200c07602a012405e02400f0048380e806002900e00002e80fd03f01bc0ce038016009c00e1c0c203a01880a80400000c07b02f0148094034012807c382080ec032014008c02400b0e06b02c814c06c01d00c003400c2010e084040015c0a00370120058401a806a02f00f0004282040c604b013006402201000488020806c02a0130028008301e80f002200a0028010180d805a026808401c00c002070328118072030015807002e1c0fe06002480b405200f00187d01e208404101ac0a8039015008c01a2010006102b80dc0660240090704081d00ce04b013804401e1c0fc06f02d00c404401a00707043818c06002100d805c0141c10c05901b00a003a0180030702300d404c01c0048004301ec0c005300c80500160050e013008000c004100f40780388148094034017007c0102407402c0148080000140d4065026812405601e0060010401fc0f205e01c00bc04a01500388d01d20870388168036015009803800e200f004a02080e404001a0050020402180e805901b00c804801f0030803d815c0a6050018007402800b1006b02f01500520230068010382000fe07e01c00c40440030e08403b81b006e02d01300703820808c02b009003c0180090e0020008000182040f204b017809402e0110028803a819406802e01080640201c0f4064026812406a03300f0703781a807402c01400583680c904101e40ec03901780a00160071007a025012408203101580800142010807502c814c06e02e0118034402000be03200e8040006180fe06f03500d805802a00c8703c00e004801f00d0048300cc04201700700300101810e0740338140036016008803c401f80c205401a807802a01400488032816809604601280700081c10207b03b80d005a0270110014402180d806b032014807403000c00184800800200007a02fc10e07103080dc05c024007001c401e40f004101c80cc04000a0040804081d80ca049015806002200f1008002f8128064029008000c381f80de06402a00d405802a00d08035016808c02500980300081c10807703a016405a01e00a0034401fc0ce04c01c006c02a0090e0020008000181ec0ae052018808803200b0028803d01d40c0034013808c02e1c0d806b03180e806002600f80184021806c02f014007002c1b404c81f80e206f03380d406202b0110804101e40c6047017805c0241c10207502980e405c0190080020402000e805f02800e002c0130018804301fc0ec05e02900d805201810084030815004801a00a00380122006e02c0130074002140f607703601900c0034016809c00e2408201b00a803c00c0020c07a03c00cc05401f0050014381a80ca05a026809403c00c00208043815c09803a01800840161c0640280118044000174047821c0d605f02f00a403600d00388042018005802300b005001e1c08401900800180041410206c032015007203000d0060402180fe06a02300d80540120060803881940a404a01a009403e0131007703a012c06e02d013007000a200fc07602d013405e00e00187040014c0a003801700740220081007903c01640980330120084008200f402700f00280120010c082033812408e03501900ac040200de03a01880a00440000da02140ea05a01c80a00360170038700100040000c100057029813008403800e802c0122410207b03a019c0680270100058402080bc03000f00600240030e07a031817c0940330130040014200ca04b023811805c02500e00104014806c02c014807c0320050e07e01a80c80460130060020381dc0d806102680dc05a0240108803c01900a802a00d004401c1c0fe07202481040560150078704382180d605902800e804400d00309d01ca08103681940a40390158088381e8094041019809803e00a0030803c81840b204c01b00bc0480211007b03380d00620270100058381a808c02800d00480180040e0860378190074018008803800e2010e05e02d010804a01b00a8024401dc0c604b02380dc05401c00c8800100040000c0fc06001c00b005202300b8704201c80ae053028007402800b0028904101d80a8035019007801a0081008003a017c09a02d009804000623406d81d008e04601d00c804c01c003080408148068033012807c01e1c0fc07203881bc06202a01180384021c0ea06301b805c02400d0038804301ac0d405002600b003a01a0040903f817807002f01480880061c0f6057029810806001900a002c401e80f005c02080b804200a0e08203c8184092035010006c02a200ec06502580d80560180088014401dc0d805f02680b402600c00208042015007202400f00580121c00400100003d01f80d4063023009801c00c0e076032812c06c03201580843810406e03100f00280101810405e02600bc02e0120018704201dc0e805701c80b40480201006f02a00d40460180088603901840a604201c007402a0141008602e014005802200d0018380080020000607b02900a403e0190058014382040f406d01a00a80360070e08702f811c07401c00b004c012200f204d019809401a0040da036c0b9
theorem color123node188 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xd7cff6bcbbd69d3ec607ffffffffffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab123 (decode 12 packed123node188).1 _ inv (by decide +kernel)

theorem color123node189 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7cff6bcbbd69d3ec607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 133 (by decide) inv
  · have h : 0xf7cff6bcbbd69d3ec607ffffffffffffff &&& row width123 keeps123 133 =
        0x338b76bc9bd6953ec603dffffffdffffff := by decide +kernel
    rw [h]
    exact color123node187 F lin
  · have h : drop 0xf7cff6bcbbd69d3ec607ffffffffffffff 133 = 0xd7cff6bcbbd69d3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node188 F lin

theorem color123node190 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7dff6bcbbd69d3ec607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 124 (by decide) inv
  · have h : 0xf7dff6bcbbd69d3ec607ffffffffffffff &&& row width123 keeps123 124 =
        0x64d3f6b8bbd69d3e86076fffffffffefff := by decide +kernel
    rw [h]
    exact color123node186 F lin
  · have h : drop 0xf7dff6bcbbd69d3ec607ffffffffffffff 124 = 0xf7cff6bcbbd69d3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node189 F lin

theorem color123node191 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7dff6bcfbd69d3ec607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 102 (by decide) inv
  · have h : 0xf7dff6bcfbd69d3ec607ffffffffffffff &&& row width123 keeps123 102 =
        0xb7def6bc53560d3ec607fff7bffbffffff := by decide +kernel
    rw [h]
    exact color123node185 F lin
  · have h : drop 0xf7dff6bcfbd69d3ec607ffffffffffffff 102 = 0xf7dff6bcbbd69d3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node190 F lin

theorem color123node192 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7dff6bcfbd6bd3ec607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 85 (by decide) inv
  · have h : 0xf7dff6bcfbd6bd3ec607ffffffffffffff &&& row width123 keeps123 85 =
        0x77ddf6bc7bd6a13a8607fffff777ffffff := by decide +kernel
    rw [h]
    exact color123node184 F lin
  · have h : drop 0xf7dff6bcfbd6bd3ec607ffffffffffffff 85 = 0xf7dff6bcfbd69d3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node191 F lin

theorem color123node193 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7dff6bcfbd6bf3ec607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 81 (by decide) inv
  · have h : 0xf7dff6bcfbd6bf3ec607ffffffffffffff &&& row width123 keeps123 81 =
        0xf7dfd6bcf3d6aa1cc207fffffbbf7fffff := by decide +kernel
    rw [h]
    exact color123node183 F lin
  · have h : drop 0xf7dff6bcfbd6bf3ec607ffffffffffffff 81 = 0xf7dff6bcfbd6bd3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node192 F lin

theorem color123node194 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xf7dff6bcfbd6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 68 (by decide) inv
  · have h : 0xf7dff6bcfbd6bf3ed607ffffffffffffff &&& row width123 keeps123 68 =
        0xf7dbf6bcfbd6b6261407ffffffcffffbff := by decide +kernel
    rw [h]
    exact color123node182 F lin
  · have h : drop 0xf7dff6bcfbd6bf3ed607ffffffffffffff 68 = 0xf7dff6bcfbd6bf3ec607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node193 F lin

theorem color123node195 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffdff6bcfbd6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 131 (by decide) inv
  · have h : 0xffdff6bcfbd6bf3ed607ffffffffffffff &&& row width123 keeps123 131 =
        0xa957f4bcfb56bf1ed605bffffffff7ffff := by decide +kernel
    rw [h]
    exact color123node181 F lin
  · have h : drop 0xffdff6bcfbd6bf3ed607ffffffffffffff 131 = 0xf7dff6bcfbd6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node194 F lin

theorem color123node196 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffdffebcfbd6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 115 (by decide) inv
  · have h : 0xffdffebcfbd6bf3ed607ffffffffffffff &&& row width123 keeps123 115 =
        0xffdf8e30f9d6bf3ed007fbefffffdfffff := by decide +kernel
    rw [h]
    exact color123node180 F lin
  · have h : drop 0xffdffebcfbd6bf3ed607ffffffffffffff 115 = 0xffdff6bcfbd6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node195 F lin

theorem color123node197 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffdfffbcfbd6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 112 (by decide) inv
  · have h : 0xffdfffbcfbd6bf3ed607ffffffffffffff &&& row width123 keeps123 112 =
        0xfbdf692cfb96bf2ed607fddffffffbffff := by decide +kernel
    rw [h]
    exact color123node179 F lin
  · have h : drop 0xffdfffbcfbd6bf3ed607ffffffffffffff 112 = 0xffdffebcfbd6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node196 F lin

theorem color123node198 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffdfffbcffd6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 98 (by decide) inv
  · have h : 0xffdfffbcffd6bf3ed607ffffffffffffff &&& row width123 keeps123 98 =
        0xffdfefbcc592be3ed407fffbdfffbfffff := by decide +kernel
    rw [h]
    exact color123node178 F lin
  · have h : drop 0xffdfffbcffd6bf3ed607ffffffffffffff 98 = 0xffdfffbcfbd6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node197 F lin

theorem color123node199 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffdfffbcfff6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 93 (by decide) inv
  · have h : 0xffdfffbcfff6bf3ed607ffffffffffffff &&& row width123 keeps123 93 =
        0xfddfff3cfc343f36d607fffdeffffdffff := by decide +kernel
    rw [h]
    exact color123node177 F lin
  · have h : drop 0xffdfffbcfff6bf3ed607ffffffffffffff 93 = 0xffdfffbcffd6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node198 F lin

theorem color123node200 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffbcfff6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 125 (by decide) inv
  · have h : 0xffffffbcfff6bf3ed607ffffffffffffff &&& row width123 keeps123 125 =
        0xfc23ffb4fff4bf3e5606efffffffffdfff := by decide +kernel
    rw [h]
    exact color123node176 F lin
  · have h : drop 0xffffffbcfff6bf3ed607ffffffffffffff 125 = 0xffdfffbcfff6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node199 F lin

theorem color123node201 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffcfff6bf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 110 (by decide) inv
  · have h : 0xfffffffcfff6bf3ed607ffffffffffffff &&& row width123 keeps123 110 =
        0xfefdbbc0ffe6bf3ad607fe7ffffffeffff := by decide +kernel
    rw [h]
    exact color123node175 F lin
  · have h : drop 0xfffffffcfff6bf3ed607ffffffffffffff 110 = 0xffffffbcfff6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node200 F lin

theorem color123node202 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffcfffebf3ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 91 (by decide) inv
  · have h : 0xfffffffcfffebf3ed607ffffffffffffff &&& row width123 keeps123 91 =
        0xff7fffdcb7683f3cd607fffebfffff7fff := by decide +kernel
    rw [h]
    exact color123node174 F lin
  · have h : drop 0xfffffffcfffebf3ed607ffffffffffffff 91 = 0xfffffffcfff6bf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node201 F lin

theorem color123node203 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffcfffebf7ed607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 78 (by decide) inv
  · have h : 0xfffffffcfffebf7ed607ffffffffffffff &&& row width123 keeps123 78 =
        0xeffffbfcfefe9b429607fffffd7fefffff := by decide +kernel
    rw [h]
    exact color123node173 F lin
  · have h : drop 0xfffffffcfffebf7ed607ffffffffffffff 78 = 0xfffffffcfffebf3ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node202 F lin

theorem color123node204 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffcfffebf7fd607ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 72 (by decide) inv
  · have h : 0xfffffffcfffebf7fd607ffffffffffffff &&& row width123 keeps123 72 =
        0xffbfffecfffab6694607fffffedfffbfff := by decide +kernel
    rw [h]
    exact color123node172 F lin
  · have h : drop 0xfffffffcfffebf7fd607ffffffffffffff 72 = 0xfffffffcfffebf7ed607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node203 F lin

theorem color123node205 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffcfffebf7fde07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 67 (by decide) inv
  · have h : 0xfffffffcfffebf7fde07ffffffffffffff &&& row width123 keeps123 67 =
        0xffefb7f8edfebb7f9807fffffffedfefff := by decide +kernel
    rw [h]
    exact color123node167 F lin
  · have h : drop 0xfffffffcfffebf7fde07ffffffffffffff 67 = 0xfffffffcfffebf7fd607ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node204 F lin

theorem color123node206 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffefffebf7fde07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 105 (by decide) inv
  · have h : 0xfffffffefffebf7fde07ffffffffffffff &&& row width123 keeps123 105 =
        0xfff6d552fffe3f7fda07ffaffffffff7ff := by decide +kernel
    rw [h]
    exact color123node158 F lin
  · have h : drop 0xfffffffefffebf7fde07ffffffffffffff 105 = 0xfffffffcfffebf7fde07ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node205 F lin

theorem color123node207 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffefffeff7fde07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 86 (by decide) inv
  · have h : 0xfffffffefffeff7fde07ffffffffffffff &&& row width123 keeps123 86 =
        0xfffbfffed9987f7fcc07ffffcffffffbff := by decide +kernel
    rw [h]
    exact color123node151 F lin
  · have h : drop 0xfffffffefffeff7fde07ffffffffffffff 86 = 0xfffffffefffebf7fde07ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node206 F lin

theorem color123node208 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffefffeffffde07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 79 (by decide) inv
  · have h : 0xfffffffefffeffffde07ffffffffffffff &&& row width123 keeps123 79 =
        0xfffff7fefdfef8f70007fffffbefdfffff := by decide +kernel
    rw [h]
    exact color123node142 F lin
  · have h : drop 0xfffffffefffeffffde07ffffffffffffff 79 = 0xfffffffefffeff7fde07ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node207 F lin

theorem color123node209 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffefffeffffdf07ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 64 (by decide) inv
  · have h : 0xfffffffefffeffffdf07ffffffffffffff &&& row width123 keeps123 64 =
        0xedeffb7afedeffb79707ffffffffedefff := by decide +kernel
    rw [h]
    exact color123node135 F lin
  · have h : drop 0xfffffffefffeffffdf07ffffffffffffff 64 = 0xfffffffefffeffffde07ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node208 F lin

theorem color123node210 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffefffeffffdf17ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 60 (by decide) inv
  · have h : 0xfffffffefffeffffdf17ffffffffffffff &&& row width123 keeps123 60 =
        0xff57ffd4fff47ffd5b17ffffffffff57ff := by decide +kernel
    rw [h]
    exact color123node124 F lin
  · have h : drop 0xfffffffefffeffffdf17ffffffffffffff 60 = 0xfffffffefffeffffdf07ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node209 F lin

theorem color123node211 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffffffeffffdf17ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 104 (by decide) inv
  · have h : 0xfffffffffffeffffdf17ffffffffffffff &&& row width123 keeps123 104 =
        0xfffb6661fffebfffcd17ffcffffffffbff := by decide +kernel
    rw [h]
    exact color123node111 F lin
  · have h : drop 0xfffffffffffeffffdf17ffffffffffffff 104 = 0xfffffffefffeffffdf17ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node210 F lin

theorem color123node212 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffffffffffffdf17ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 88 (by decide) inv
  · have h : 0xffffffffffffffffdf17ffffffffffffff &&& row width123 keeps123 88 =
        0xffeffffb6ccd3fff9617ffff6fffffefff := by decide +kernel
    rw [h]
    exact color123node98 F lin
  · have h : drop 0xffffffffffffffffdf17ffffffffffffff 88 = 0xfffffffffffeffffdf17ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node211 F lin

theorem color123node213 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffffffffffffff17ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 69 (by decide) inv
  · have h : 0xffffffffffffffffff17ffffffffffffff &&& row width123 keeps123 69 =
        0xfff7fffdffff6d552b07ffffffaffff7ff := by decide +kernel
    rw [h]
    exact color123node85 F lin
  · have h : drop 0xffffffffffffffffff17ffffffffffffff 69 = 0xffffffffffffffffdf17ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node212 F lin

theorem color123node214 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffffffffffffff57ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 62 (by decide) inv
  · have h : 0xffffffffffffffffff57ffffffffffffff &&& row width123 keeps123 62 =
        0xf9fbfe7eff9fbfe7ec57fffffffff9fbff := by decide +kernel
    rw [h]
    exact color123node70 F lin
  · have h : drop 0xffffffffffffffffff57ffffffffffffff 62 = 0xffffffffffffffffff17ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node213 F lin

theorem color123node215 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffffffffffffff77ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 61 (by decide) inv
  · have h : 0xffffffffffffffffff77ffffffffffffff &&& row width123 keeps123 61 =
        0xfecfffb3ffecfffb3667fffffffffecfff := by decide +kernel
    rw [h]
    exact color123node53 F lin
  · have h : drop 0xffffffffffffffffff77ffffffffffffff 61 = 0xffffffffffffffffff57ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node214 F lin

theorem color123node216 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xfffffffffffffffffff7ffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 63 (by decide) inv
  · have h : 0xfffffffffffffffffff7ffffffffffffff &&& row width123 keeps123 63 =
        0xf5f7fd7dff5f7fd7daa7fffffffff5f7ff := by decide +kernel
    rw [h]
    exact color123node36 F lin
  · have h : drop 0xfffffffffffffffffff7ffffffffffffff 63 = 0xffffffffffffffffff77ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node215 F lin

theorem color123node217 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active123 0xffffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab123 59 (by decide) inv
  · have h : 0xffffffffffffffffffffffffffffffffff &&& row width123 keeps123 59 =
        0xff9bffe6fff9bffe6d8fffffffffff9bff := by decide +kernel
    rw [h]
    exact color123node19 F lin
  · have h : drop 0xffffffffffffffffffffffffffffffffff 59 = 0xfffffffffffffffffff7ffffffffffffff := by decide +kernel
    rw [h]
    exact color123node216 F lin

end EFLM33Root23
