module
public import EFL13.F2Q0.Color39Table
public import EFL13.F2Q0.Color39_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packed39node23 : Nat := 0x2b80c405a01b006001c00a1c10208003e80f407601e009800c40188094049023011006a0250120020481940bc05902c00f007002f00a802c48134080034016008402e00f0e06c035019c0cc04b01c80a804401012033013007402c0010a07b019008c02400a00480103813807e030014007c0320060e03701580800340000a06302a014809e04101b00b803800d1207403901bc09803e01d00a402800e12076032009c03001100106d01880ae04001a806801a0080e03e01b009403e01400800083819009604a02300cc04e0240030802080c005802300a80240061c07e03d01b80a00400180078702700c405a01b00c801c00a1c0ce02900f004c0021410208003e80f007601c00b8703881300560120070030301b00cc05902680e404c0110e06a02f016005e0160050010381940a805202780d005c0210058802480e005402200005d01c606c035019c0cc05d01c803c018200ae05202780d405c01f00387031013806202801080580161c0fa02900e0050002140920360110000200f406802c00d804c0200030e04d019809803a0120048604001ec09403b00d002000a1c10206502000f807001e00c800840104060027011806001a0040e07103180f006402500a8044014200c804602200dc05a0240030703b01c80de04c01d00ac02e00e11a02ec0e404d02000b003c0120078702b81500a404f01880b803e00b10062025012408c04401280900100021206401b80a403601a003000c3813807a03500e806002000d0e06a03380e405a0220020602c80cc04c0160008503b01d00e206f01d00a00260111005d01f80c80400150070603f810407c01c00a0014301940b003c01a00bc02e00a00388033012c06002701180300121c07002a010806400017407f813406002c010005801e0080e07f02480d80440110020604001f40f604001d80840240021006302080f006402500e005c01a200c804b02300cc04e0240030703b01d00e206f01d009802a0091007202600ac03c019007000c381500a404f01a00b804600a0038803100f806a02900d80500201c0ba0370150060000140dc05e02c816005e00c0028702700fc07a02d00f804c0161c088031014007400217406e81b80d806a03381980720270100030481900ae05402780dc05c0210e065025810007002a00f00480142009c03d01a00b40440180018702e00c002000b0010503f812809203601200003011006202800a0004280cc05801c00d001c00a180c403e01a809404601900487038813404c01d00b80440101c0c605202080f006401500700344020410007b01d806c02c0060020803b01d00e406f01d00ac02600f11a02e40dc06c035019c0cc04b01c80a803c240f602700e0058002140ac030010003800e14078036013006c02200b00207032013009404401980ac0480021008103f80ec0440170000603e810406802300a800c3017006a029009003c0180060e06302300fc06402500f8040014200ca05d02c816007002f00a0020401880bc040018808403400d0e04e01e80dc05001d00c0014381d80e807203881bc07402d00980244e80ad02400c004e0110060008301d80c8037012806800e0050e06202600d405602300a802c3820410007f03e81ec07803b00e005c481c805201e0098004281a809c034014008800c0030e06e032812c07002a00d8028381d00e206f02680e804c01600808031810406401200700340081c0ba05c02c816007c03301780504019c0cc03f01c80b003e00f0040802b81580a805202780c405c01d0048901b00b404001900005d012206e02e80fc04001a005001c381d00e204d01d00b002401100408037813007c02b00d805001c0041007601b80b402e0000a07c02501240900460220090004200c604101b009403801900287019009803c0160008502000c0054021009803c01a1c0c4035014808c03000c0c05c01e80e003e0060018603281780b205801e00d005e0150058902b81580a804f01880b803a0091006c035019c0cc04b01c809c04401013a03e40d804e01e80b4036018006800c4013406a02c00f00480220070e08104001fc0f803f01d8080028200f603c019008802e00e0048702300e004a01600580180081c0dc06a033012c0800390150028010240e002700a80042012409004401800980480100028803201780ba05c02c00cc05e0130078903e813005201d00d00300041c0ca03e01a00a00420190c06302b81580a805202780d805c01f1204a01b80ac0460000ba03840c605201b00a004400e0028704082000fe07d03e01ec0760200098902b813c06602e00e803400c1c0bc05d02e01640b00380178054016240c804b01e809c036018008803040138092048023011005a02400108019009803c0160008503b01c80e207003780e805401a0048902b00fc06201f00c804000e1c09804101f00c005201c00a0010401ac080025010803c014180ca04d01a00b00240080018702500dc05602300005d01ae06e035019c0cc04001c80a80160081208103f81f40f803e01d806c0320021204101e00c805602300a8034380f406002c00f004c0220030e06501a009404201700606036018c09c03f01b008002000a10080032012806e01a0030014381d80e8072037813007402900a00384813407002600f804800e0040e05a0198058002100e005702b01500a404f0170070012240c40490240118062028012003c400d405a02200c00002e80c8037014808002400e0038703e819407c03400f00500041c0ae05602780fc06202e00f8020401d80e006f02600e805601500788026810007002100b00280061c09c04802300c005a0240058704000f405801b009804000a1c0c604a01b00a803400c0c072019809803000d0a04101900940460190048010381ac0b40110030403e014805001c0008504081fc09203b01100003680d702d40dc06b03501980b403900e803000c2410208003f81f40f803b00e0048006240f604601f80c803e00a00407026010407c030014808c0320041006501e00b0036015008801c380e005602200b8000280c404e01e00b0004281d80e4070037812c07402a00d0024481b00c604e01b00b404000d0e05002000dc04200f0028603201780ba05c02c00cc05e0140070903a018806a02500c00400161c094049024011006802801200084680dc06c03581a807202c0c04a02481200540240000603201740b805801980bc03000f1005e02000dc042016007000c38198096041018009c03800d0040801f00d004a02000a004000c1c0f8046014007c002140c4035015808802a0110c08103280e00360190038010381c409c02d0090028012180a003f01b003000a1409803c01880a40460170058704001fc0fa03b00f00680041f4071814206402b814009e03f01b80b803e0071208104001fc0fa07c03d80ec0360021207603a01c40de03d01d00a00300111205602a00d80460000a04d02280e00580090018603601ac0d406601c809c04400e1003301480740260010a070018809402e00f0068020381b804c02100d002c00a180c405e02e01680b00350178064020240ca05d02580d005401200600184013008203e01800ac03801400208031813806402d01000580141f407602700b4044016003000c380cc05401c009004400e180ce02800f800420190098037014807402e00e0e06502d012c0680270060602f01740b805801f00e005e0141007401a80ac0340000a04f02080c804a02300680203815c0a80300170084016180e206f02b013407402c00480104020410007f03e81ec08a0020e06301b00980360190080014381f007e03b010006001e00a0fa033c0ae05602a013c06202e00f801c401ec08a0320008403b00dc0560170000503a01c40de04c01d00a402000a1004b01800a80420160070030381ac0c403501380880220080e07d03280f806801900306040813807a02d00d806001a00310064019809403a01a00480083818c06c02c011804c008180b203800a0303701b00d406703300e40500200058904001fc0f803f01d804801e00511a02cc08b
theorem color39node23 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3b857dcfc77d5ff73ffffffffffffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab39 (decode 14 packed39node23).1 _ inv (by decide +kernel)

theorem color39node24 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3ba57dcfc77d5ff73ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 121 (by decide) inv
  · have h : 0x3ba57dcfc77d5ff73ffffffffffffffff &&& row width39 keeps39 121 =
        0x2575cbc76d57f73f7feffdfffffffff := by decide +kernel
    rw [h]
    exact color39node22 F lin
  · have h : drop 0x3ba57dcfc77d5ff73ffffffffffffffff 121 = 0x3b857dcfc77d5ff73ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node23 F lin

theorem color39node25 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3ba57dcfc77d5ff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 66 (by decide) inv
  · have h : 0x3ba57dcfc77d5ff77ffffffffffffffff &&& row width39 keeps39 66 =
        0x3ba575cbc76d57807ffffffeff7fbffff := by decide +kernel
    rw [h]
    exact color39node21 F lin
  · have h : drop 0x3ba57dcfc77d5ff77ffffffffffffffff 66 = 0x3ba57dcfc77d5ff73ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node24 F lin

theorem color39node26 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3bad7dcfc77d5ff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 119 (by decide) inv
  · have h : 0x3bad7dcfc77d5ff77ffffffffffffffff &&& row width39 keeps39 119 =
        0x1ba801cdc77d5fb75fafffff7ffffffff := by decide +kernel
    rw [h]
    exact color39node20 F lin
  · have h : drop 0x3bad7dcfc77d5ff77ffffffffffffffff 119 = 0x3ba57dcfc77d5ff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node25 F lin

theorem color39node27 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3bad7ddfc77d5ff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 104 (by decide) inv
  · have h : 0x3bad7ddfc77d5ff77ffffffffffffffff &&& row width39 keeps39 104 =
        0x3b2d5813477d5ff67bdfbffffffefffff := by decide +kernel
    rw [h]
    exact color39node19 F lin
  · have h : drop 0x3bad7ddfc77d5ff77ffffffffffffffff 104 = 0x3bad7dcfc77d5ff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node26 F lin

theorem color39node28 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3bad7ddfcf7d5ff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 95 (by decide) inv
  · have h : 0x3bad7ddfcf7d5ff77ffffffffffffffff &&& row width39 keeps39 95 =
        0x2ba97ddfc8095dd77ffff6ffbffffffff := by decide +kernel
    rw [h]
    exact color39node18 F lin
  · have h : drop 0x3bad7ddfcf7d5ff77ffffffffffffffff 95 = 0x3bad7ddfc77d5ff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node27 F lin

theorem color39node29 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3bad7ddfcf7ddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 83 (by decide) inv
  · have h : 0x3bad7ddfcf7ddff77ffffffffffffffff &&& row width39 keeps39 83 =
        0x39ad7d9fce7086f37ffffbdffffbfffff := by decide +kernel
    rw [h]
    exact color39node17 F lin
  · have h : drop 0x3bad7ddfcf7ddff77ffffffffffffffff 83 = 0x3bad7ddfcf7d5ff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node28 F lin

theorem color39node30 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fad7ddfcf7ddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 126 (by decide) inv
  · have h : 0x3fad7ddfcf7ddff77ffffffffffffffff &&& row width39 keeps39 126 =
        0x40c7d5f8d7cdf777f7dffbffffffffff := by decide +kernel
    rw [h]
    exact color39node16 F lin
  · have h : drop 0x3fad7ddfcf7ddff77ffffffffffffffff 126 = 0x3bad7ddfcf7ddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node29 F lin

theorem color39node31 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3faf7ddfcf7ddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 117 (by decide) inv
  · have h : 0x3faf7ddfcf7ddff77ffffffffffffffff &&& row width39 keeps39 117 =
        0x37a204df4b7ddfe76fbbffffdffffffff := by decide +kernel
    rw [h]
    exact color39node15 F lin
  · have h : drop 0x3faf7ddfcf7ddff77ffffffffffffffff 117 = 0x3fad7ddfcf7ddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node30 F lin

theorem color39node32 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3faf7fdfcf7ddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 109 (by decide) inv
  · have h : 0x3faf7fdfcf7ddff77ffffffffffffffff &&& row width39 keeps39 109 =
        0x2fab7a02cf79dfd77bd7ffffffdffffff := by decide +kernel
    rw [h]
    exact color39node14 F lin
  · have h : drop 0x3faf7fdfcf7ddff77ffffffffffffffff 109 = 0x3faf7ddfcf7ddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node31 F lin

theorem color39node33 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3faf7fdfdf7ddff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 96 (by decide) inv
  · have h : 0x3faf7fdfdf7ddff77ffffffffffffffff &&& row width39 keeps39 96 =
        0x1fa77fdfd005dbb75ffff5ff7ffffffff := by decide +kernel
    rw [h]
    exact color39node13 F lin
  · have h : drop 0x3faf7fdfdf7ddff77ffffffffffffffff 96 = 0x3faf7fdfcf7ddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node32 F lin

theorem color39node34 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3faf7fdfdf7fdff77ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 85 (by decide) inv
  · have h : 0x3faf7fdfdf7fdff77ffffffffffffffff &&& row width39 keeps39 85 =
        0x37af7edfdb7206e77dfffb7fffeffffff := by decide +kernel
    rw [h]
    exact color39node12 F lin
  · have h : drop 0x3faf7fdfdf7fdff77ffffffffffffffff 85 = 0x3faf7fdfdf7ddff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node33 F lin

theorem color39node35 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3faf7fdfdf7fdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 71 (by decide) inv
  · have h : 0x3faf7fdfdf7fdfff7ffffffffffffffff &&& row width39 keeps39 71 =
        0x3fae7f5fdd7edf8836fffffeeff7fffff := by decide +kernel
    rw [h]
    exact color39node11 F lin
  · have h : drop 0x3faf7fdfdf7fdfff7ffffffffffffffff 71 = 0x3faf7fdfdf7fdff77ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node34 F lin

theorem color39node36 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fef7fdfdf7fdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 122 (by decide) inv
  · have h : 0x3fef7fdfdf7fdfff7ffffffffffffffff &&& row width39 keeps39 122 =
        0x4f6fd79f5fcdff7f7fdffbfffffffff := by decide +kernel
    rw [h]
    exact color39node10 F lin
  · have h : drop 0x3fef7fdfdf7fdfff7ffffffffffffffff 122 = 0x3faf7fdfdf7fdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node35 F lin

theorem color39node37 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fefffdfdf7fdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 115 (by decide) inv
  · have h : 0x3fefffdfdf7fdfff7ffffffffffffffff &&& row width39 keeps39 115 =
        0x3de0879dde7fdffb77befffff7fffffff := by decide +kernel
    rw [h]
    exact color39node9 F lin
  · have h : drop 0x3fefffdfdf7fdfff7ffffffffffffffff 115 = 0x3fef7fdfdf7fdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node36 F lin

theorem color39node38 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fefffffdf7fdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 105 (by decide) inv
  · have h : 0x3fefffffdf7fdfff7ffffffffffffffff &&& row width39 keeps39 105 =
        0x3eefb822df7f9ffd7edf7ffffffdfffff := by decide +kernel
    rw [h]
    exact color39node8 F lin
  · have h : drop 0x3fefffffdf7fdfff7ffffffffffffffff 105 = 0x3fefffdfdf7fdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node37 F lin

theorem color39node39 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fefffffdfffdfff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 91 (by decide) inv
  · have h : 0x3fefffffdfffdfff7ffffffffffffffff &&& row width39 keeps39 91 =
        0x3eefbfffc08f9bfd6ffff7effbfffffff := by decide +kernel
    rw [h]
    exact color39node7 F lin
  · have h : drop 0x3fefffffdfffdfff7ffffffffffffffff 91 = 0x3fefffffdf7fdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node38 F lin

theorem color39node40 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fefffffdfffffff7ffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 81 (by decide) inv
  · have h : 0x3fefffffdfffffff7ffffffffffffffff &&& row width39 keeps39 81 =
        0x3f6fffefdfb0277e7bfffbf7fffefffff := by decide +kernel
    rw [h]
    exact color39node6 F lin
  · have h : drop 0x3fefffffdfffffff7ffffffffffffffff 81 = 0x3fefffffdfffdfff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node39 F lin

theorem color39node41 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0x3fefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 67 (by decide) inv
  · have h : 0x3fefffffdffffffffffffffffffffffff &&& row width39 keeps39 67 =
        0x3fefeff7dfdfef809dfffffefeff7ffff := by decide +kernel
    rw [h]
    exact color39node5 F lin
  · have h : drop 0x3fefffffdffffffffffffffffffffffff 67 = 0x3fefffffdfffffff7ffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node40 F lin

theorem color39node42 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0xbfefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 131 (by decide) inv
  · have h : 0xbfefffffdffffffffffffffffffffffff &&& row width39 keeps39 131 =
        0x800007ffc00fffffff3ff7fffffffffff := by decide +kernel
    rw [h]
    exact color39node4 F lin
  · have h : drop 0xbfefffffdffffffffffffffffffffffff 131 = 0x3fefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node41 F lin

theorem color39node43 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0xffefffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 130 (by decide) inv
  · have h : 0xffefffffdffffffffffffffffffffffff &&& row width39 keeps39 130 =
        0x400ff803dff007ffff5ffbfffffffffff := by decide +kernel
    rw [h]
    exact color39node3 F lin
  · have h : drop 0xffefffffdffffffffffffffffffffffff 130 = 0xbfefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node42 F lin

theorem color39node44 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0xffffffffdffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 120 (by decide) inv
  · have h : 0xffffffffdffffffffffffffffffffffff &&& row width39 keeps39 120 =
        0x3ff00003dfffff803f9ffffefffffffff := by decide +kernel
    rw [h]
    exact color39node2 F lin
  · have h : drop 0xffffffffdffffffffffffffffffffffff 120 = 0xffefffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node43 F lin

theorem color39node45 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active39 0xfffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab39 97 (by decide) inv
  · have h : 0xfffffffffffffffffffffffffffffffff &&& row width39 keeps39 97 =
        0x3fefffffe00007803ffff3fefffffffff := by decide +kernel
    rw [h]
    exact color39node1 F lin
  · have h : drop 0xfffffffffffffffffffffffffffffffff 97 = 0xffffffffdffffffffffffffffffffffff := by decide +kernel
    rw [h]
    exact color39node44 F lin

end EFLF2Q0
