module
public import EFL13.M33Three.Root22.Color122Table
public import EFL13.M33Three.Root22.Color122_0001
public import EFL13.M33Three.Root22.Color122_0002
public import EFL13.M33Three.Root22.Color122_0004
public import EFL13.M33Three.Root22.Color122_0005
public import EFL13.M33Three.Root22.Color122_0006
public import EFL13.M33Three.Root22.Color122_0008
public import EFL13.M33Three.Root22.Color122_0009
public import EFL13.M33Three.Root22.Color122_0010
public import EFL13.M33Three.Root22.Color122_0011
public import EFL13.M33Three.Root22.Color122_0012
public import EFL13.M33Three.Root22.Color122_0013
public import EFL13.M33Three.Root22.Color122_0014
public import EFL13.M33Three.Root22.Color122_0015
public import EFL13.M33Three.Root22.Color122_0016
public import EFL13.M33Three.Root22.Color122_0017
public import EFL13.M33Three.Root22.Color122_0018
public import EFL13.M33Three.Root22.Color122_0019
public import EFL13.M33Three.Root22.Color122_0020
@[expose] public section

namespace EFLM33Root22
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packed122node533 : Nat := 0x2080f007402300c00580210058803d019c0a6052011805801e0031008d033013406c02b01100700142011e03c01980b403e01100207046018009404701a009c02a00c1008e040813006e01400700243821c0ec06102c80940320120080804401b407402f014007800e1c0040010000304201ec05402000b803400c1c0c605601c80c804c01b00c0703b81900ae03801200680260051008b04501c80d403b01700a401023408e03900a40400170070018381dc05e02601200700221811806902680e404401a00507041014c06002a011802c3020409804a01d809c03c0070e08a03a01900ae03200c804c0082006e02e0108024002140ec06301e00940240000c04700a803000a0020a08803c016408c03a019806c3822c10e07b01c00d005a00d0040804682100c005201b005001e1c0f4066015807c02c01000187d01a608d042020806c0330048604381d00c805701380900081c11606a02900b803601900a0704781a40a603201180600161c11805f02b00e405e0200c08a03b81b403c01c009804400e200040010000303c013406002c01100340061c10203b014005801e0080c07a033016407003400f805400a2011c07601b80a404a0120080704401ec09403a016805c0180061004702300f005602100d00283e80bf04582040c005f029005000e1c0ee06a025011c0520130060014402340c8036018009c0220080e08203081180540230058028381e80da037014008802c0060e074033818c04c021008000c3821005e02000680240021811808a03901a409803b00c0038400700320120078008282200f005501c80cc05a0040e08701c00d005601e00d8604781980a603c019006802a1c0ec03a01700b004a0000da02ac11a07803000d806002700407047019808e029011005c0181c11808b03901640aa03b0070024401a805c02c00f8050006180f605001c00d005a0050c08203a018404a015008002c00e2011408102f815806e02a00c0704201b40d204d01980a001e00d1000200080001823c0c803c01900840260040e08803b80bc04c02400e0044381e80ce039010006c02c0060e08702b811807402b00d006401423405081e80e4053017008c0380090e08603c015c06602d00c8010381d805402100c0048006180ee06402500f004001300887047822c098038014806c01c00a1006302f80d004c0250000604200c004e00d00400043023410206702900580280050e04700b803000c0020a08c03301580aa032012006802a200d406902300ec0580220058703d81b40c205001c80bc05001e1007402c80d805601f008001c3e810d
theorem color122node533 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfdd60dd426db82ed34c01fddffffdfffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab122 (decode 6 packed122node533).1 _ inv (by decide +kernel)

private def packed122node534 : Nat := 0x8603b01b40ae02400e0048382340e806702d816404a01600800184823c0ee06e01e00bc0520220020803a811c04601700880300121c0fa07b026012806802b00f000c402100c8048019009c03000d0040800100040000c0f407201c80b805a0200098704581a80a401b00c805001c00a1007f031817c070035013008400e2011808002980c00580150058014401a40c204601d80c405001a0e07802a80d806602a00f80743e80f607702f813007202f00e0038401b40c203601a0084026180d204601980600160080c07a039019805c0200018604301f409402d00c80303022c0fe03b01a80780220070e084014007c01a00a0008603a016c0b203c013009402000610048023806802e0050010604001e00ae05501800a80480041008f03b00e004e02200e8048382340ea052018806c02c0140048803380c805802300005d019a08d03b81840b60360150094026200f606d02380e406802300e00144023010005f01d80d404c0070e07a039014c05c02700a800c3813007803301680380001811607f033816403601600a0044400bc0500210020004282100f007402400c005801f0068800e805c0180060010503e819007003101580880341c0ea05602300c80160090c08603b018c0320120040603701a80cc02900f00400141f405681c80be05b01e008402800e0e06a01b00c805801c00980203823c0ee02f01300940300110e07b03d0198068029008000c382180dc06d02800b40141811807f03481840b203b014006c0082407202e00f80240021411a06701a808802c0000c04700a803000e0020a08b03e815c08c03800c802c00a200f005502400cc05401d00b8703a81900ac03101580800341c10808003a00c004e02400680184680a1
theorem color122node534 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xb851adf466da8aed15c01b7fffffffff7fff) : Colourable 13 13 F := by

  exact accepted_sound lin tab122 (decode 4 packed122node534).1 _ inv (by decide +kernel)

private def packed122node535 : Nat := 0x8f03901980b202500c005401c2011a07a033808403801600780184023009a04701d80d003e01a0048804201fc0ee06901780b001a0051008e04501b80b604801b807402000a1206d01e00b80500130088020380080020000608804381ec0a003a016805c381d408c03801900ac0160070e05f02b00e4066026010006c381f40c803101380880180030e08b030015c06a02a00c80500082010408003c01d006c030014809046811e05901e00c405601f0070704682080ea03601280500220091007403901a807603200d8020381e00ee05f01980980480030e08803d81b40a003901a00a0382280f406402d80b803a01300808018009c0420040008504700dc05a0220060504602000c004d023807001e0071004600c005401600500106045821c09003800d005c0141c10807f02b00bc0540200068018400e806a01600004d01aa04801800b001a0060a08d042020009a0360158088038200fe06a01d006c03201400207033015805e01800a80380061c11807a039016407202e00f8024402200f007703380cc04a0160088800100040000c06402d010804c0180070c07d02300ec0680200058014381d40c804701e00c404e01a0040804502080c205701b80d40481c11c07b03701400520170c08f045816c07002600e803c01423406182280fa037018807001c0090e08803b81b405001600980443823010007f033817c06a02600a8020481e807403401580940001811607802300a8042014005801c4023410808201b00cc05a0200028801c80c004e0040008503901b80cc05501c00b80521c08e0190078030004140d406901d80bc05802200d0704381d00c201b008003400c1c11e064030016c09003c00e8028401d40a003200c000c2e80ab
theorem color122node535 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfd95adb466d38ae121c01ffffff7bffbffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab122 (decode 4 packed122node535).1 _ inv (by decide +kernel)

private def packed122node536 : Nat := 0x8703d818c0b602f01300740202011a08203c00d80600250088024401fc09803901a80b003c0140e08803380e804001b00b002838200076027011007001a0070e06a02c813407002e00f806400c200ec06e02b00dc05202400900144023c0c004801e00cc03400f0040804501f409404701880a802600c1008e03a814806402d011805c008200e4064015808403000e0018704601b40c205301a00a002a00b1000200080001e80ec06a01c00b004a0120078703201800ac04a018809c0400031008e03c01b80b603300e805c00a200ea05201b80c805a01600a07045018407603401500680101c10807b03680bc0500230c02e00080001823c0fe04c01e00d405201e00308023804c02200c0038008301f409a02b01100700320040e08001d00c004801500586039014c04201b00c00380121c10e067031816404c01f0080028468109046022809803b00f00700121c0f606301a009804001100187026812008e033016006801e1c11a08003000d806002700a8020401840ae03700900400141811007602c80e405c02800f801c402080f0052015007402800b0e08e03901b80da02d00b803800c200040010000304201fc05e02b011006001a1c11e07503200e0064025009801040128078035014803000a1810e06701d00c404601b00b07d015e08c04501b407602e014008800e2010806402b00d404001300680144023c0a604601c00c80420090e072013809002a00e0018603e81840ae03700c80480201c11007b03180e406802600e0020402380ea04a015805c02200c0e00200080001818007803101500940280040e06e02600bc05a01e00c0018381a80a4036014808c01e00a0e08d04001e00ce04d018007c02c2010e07602d80e806602c00e87d011a07203701b406e02d011803800e200ec06301d008003a01700907047011c07803101500680101c0ac03601900a40261411606a02c80b803e0190028703e81ec09803401400780061c0ea04a016006c02200c00307042013409003300c003c01a009100020008000182000fe06701a80980440150e08d03201800b6030013809402c2010406102b814c08c021008002c0142411003901780ac04801c00207d022e08c04401fc09403901600780362010805602400a80480130068704781d40c806301580600220081004d018809802800f0018603080d806a01f00a804000e1c11408003680ec04401c00c8010400080020000608b04381e80b20380128024382380b603701900a003a0120e078037013006002d00b8038382080d404601980a404000b0028802b811c07402f010803000c1c0c005302900f004e02300d00284680f504201b406402d00f803400e1c11007502b014808c020008802c0122411c05302380f00540150060028402340f405b013807402c0140028804101f40c203601280640201c10e06302c80e006201b00907035013009403701a80b003c0061008b030012007603400d003c010200040010000304781c80dc02e014808c0301c0ee057014009001c0030c08c033813407203001300883820007402b010807002e0040fa03bc11607a033816407001b00b0044401f406e031014009401c0060e08c02680ec05c02d00f80603822007202c00d005001018104053029011806802a011802c402380f6047011005c02a00c0048804501b80d404c02500a403c0130050904201d00c8048013803400e1c11e05b01e00bc05601d0020700100040000c11a07703680d806602100e0014401d80c005702b009002400f0018803f818c07403501300800321f407482200c6059018007c02401100388030011c078033010803c0181c0f407603900e005c02900d80204021c0fe07b01d00bc04600d0e08b045012007602a01200680142010807703200d804a0130080700100040000c0dc04c02500dc06802d00f0018402080e805702300c80560190058804681e00b602700e80580280051007d03a8148062026010000c3823810005300e005c02a00e0048804601a409a03901a80880081f406981c80d2037014008c03a00e0e08d03a819c0b203100d80580282011607b02d80e004c02500b8014401d00c204601d806402000b0040803d01d80da04d01c80b803e01c1008f02b012006402700c003400c200040010000304202080f003601800b40440071007702500cc058011006000c382280ae04701500840340130050804702000cc04c01e00d403c1c0fa06002900d004000f00207044021c0fe03a017809002400911a033411808802300e406802000d0024402380cc047011007002e01500508035012806401900980300061c11e07602c813407802e014807c4023410007401b00c004e0210030804582280be05701d80d40481c10e07f02980e805802300d8010401ec0ee06e017807803a0100e084034815809003300c003c01a2010407802900b4028011005801c401f40ea06d01b80c40500120040803d01900b6038015809402c0051000200080001e80bf04681fc0cc036015806c02000810088040019003c01c009804400e2011e06301e00bc04401d00907046012808e03901a009c0180051008203681a4064028010802c00c200f4061030014c05401600a800c401d80e403701700b40400190e08b03e81d40a40460188068028200040010000303500e006a02c011803c0081c10e077033816c0740330130094402100f007402a812006000d0048804501b809803b014806001c00a11a04001b40a603c010807001e0041008d04101e00a403601680500222011808b045017c0760350040703a01980aa03000a800c302200fe04a01c80bc05600c0038803b81b80b6038019807402c0051003701400780140010a08f03a81a406202500c00483811c03401900980082821c0d404601480400160060e08403201200640270100034381f40f403a01a008c0360090e07601700b00440000ba02fc0ab
theorem color122node536 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfd95adf466db8aec35c01fffffffffffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab122 (decode 12 packed122node536).1 _ inv (by decide +kernel)

theorem color122node537 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfd95adf466db8aed35c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 80 (by decide) inv
  · have h : 0xfd95adf466db8aed35c01fffffffffffffff &&& row width122 keeps122 80 =
        0xfd95adb466d38ae121c01ffffff7bffbffff := by decide +kernel
    rw [h]
    exact color122node535 F lin
  · have h : drop 0xfd95adf466db8aed35c01fffffffffffffff 80 = 0xfd95adf466db8aec35c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node536 F lin

theorem color122node538 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfdd5adf466db8aed35c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 134 (by decide) inv
  · have h : 0xfdd5adf466db8aed35c01fffffffffffffff &&& row width122 keeps122 134 =
        0xb851adf466da8aed15c01b7fffffffff7fff := by decide +kernel
    rw [h]
    exact color122node534 F lin
  · have h : drop 0xfdd5adf466db8aed35c01fffffffffffffff 134 = 0xfd95adf466db8aed35c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node537 F lin

theorem color122node539 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfdd7adf466db8aed35c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 129 (by decide) inv
  · have h : 0xfdd7adf466db8aed35c01fffffffffffffff &&& row width122 keeps122 129 =
        0xfdd60dd426db82ed34c01fddffffdfffffff := by decide +kernel
    rw [h]
    exact color122node533 F lin
  · have h : drop 0xfdd7adf466db8aed35c01fffffffffffffff 129 = 0xfdd5adf466db8aed35c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node538 F lin

theorem color122node540 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfdd7adf476db8aed35c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 108 (by decide) inv
  · have h : 0xfdd7adf476db8aed35c01fffffffffffffff &&& row width122 keeps122 108 =
        0xfdd72df416ca88ed35801fffdf7ff7ffffff := by decide +kernel
    rw [h]
    exact color122node532 F lin
  · have h : drop 0xfdd7adf476db8aed35c01fffffffffffffff 108 = 0xfdd7adf466db8aed35c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node539 F lin

theorem color122node541 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfdd7adf476db8aedb5c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 79 (by decide) inv
  · have h : 0xfdd7adf476db8aedb5c01fffffffffffffff &&& row width122 keeps122 79 =
        0xfcd7add476db826585c01ffffff9fffdffff := by decide +kernel
    rw [h]
    exact color122node531 F lin
  · have h : drop 0xfdd7adf476db8aedb5c01fffffffffffffff 79 = 0xfdd7adf476db8aed35c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node540 F lin

theorem color122node542 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfddfadf476db8aedb5c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 131 (by decide) inv
  · have h : 0xfddfadf476db8aedb5c01fffffffffffffff &&& row width122 keeps122 131 =
        0x554badf476db8aedb1401ebfffffffffefff := by decide +kernel
    rw [h]
    exact color122node530 F lin
  · have h : drop 0xfddfadf476db8aedb5c01fffffffffffffff 131 = 0xfdd7adf476db8aedb5c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node541 F lin

theorem color122node543 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfddfadf4f6db8aedb5c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 111 (by decide) inv
  · have h : 0xfddfadf4f6db8aedb5c01fffffffffffffff &&& row width122 keeps122 111 =
        0xfddb2130f6db8aedb5801fff3ffffffff7ff := by decide +kernel
    rw [h]
    exact color122node529 F lin
  · have h : drop 0xfddfadf4f6db8aedb5c01fffffffffffffff 111 = 0xfddfadf476db8aedb5c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node542 F lin

theorem color122node544 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfddfadf4f6db8eedb5c01fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 90 (by decide) inv
  · have h : 0xfddfadf4f6db8eedb5c01fffffffffffffff &&& row width122 keeps122 90 =
        0xfddeadf4d6db84a9b1401fffffdeefffffff := by decide +kernel
    rw [h]
    exact color122node528 F lin
  · have h : drop 0xfddfadf4f6db8eedb5c01fffffffffffffff 90 = 0xfddfadf4f6db8aedb5c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node543 F lin

theorem color122node545 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0xfddfadf4f6db8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 63 (by decide) inv
  · have h : 0xfddfadf4f6db8eedb5c09fffffffffffffff &&& row width122 keeps122 63 =
        0xfccfadd0f6db0eed24c09ffffffffffd9fff := by decide +kernel
    rw [h]
    exact color122node527 F lin
  · have h : drop 0xfddfadf4f6db8eedb5c09fffffffffffffff 63 = 0xfddfadf4f6db8eedb5c01fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node544 F lin

theorem color122node546 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfadf4f6db8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 144 (by decide) inv
  · have h : 0x1fddfadf4f6db8eedb5c09fffffffffffffff &&& row width122 keeps122 144 =
        0x10ccf8df4f2db8e6db5c08dfffffffdffffff := by decide +kernel
    rw [h]
    exact color122node526 F lin
  · have h : drop 0x1fddfadf4f6db8eedb5c09fffffffffffffff 144 = 0xfddfadf4f6db8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node545 F lin

theorem color122node547 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbdf4f6db8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 124 (by decide) inv
  · have h : 0x1fddfbdf4f6db8eedb5c09fffffffffffffff &&& row width122 keeps122 124 =
        0x17dde90e4f4db8eadb5c09feefffffeffffff := by decide +kernel
    rw [h]
    exact color122node525 F lin
  · have h : drop 0x1fddfbdf4f6db8eedb5c09fffffffffffffff 124 = 0x1fddfadf4f6db8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node546 F lin

theorem color122node548 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4f6db8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 121 (by decide) inv
  · have h : 0x1fddfbff4f6db8eedb5c09fffffffffffffff &&& row width122 keeps122 121 =
        0x1eddd9e14f69b8ee5b5c09ff5ffffffdfffff := by decide +kernel
    rw [h]
    exact color122node524 F lin
  · have h : drop 0x1fddfbff4f6db8eedb5c09fffffffffffffff 121 = 0x1fddfbdf4f6db8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node547 F lin

theorem color122node549 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4fedb8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 107 (by decide) inv
  · have h : 0x1fddfbff4fedb8eedb5c09fffffffffffffff &&& row width122 keeps122 107 =
        0x1fddfbff48e530eedb4009fffdfbffbffffff := by decide +kernel
    rw [h]
    exact color122node523 F lin
  · have h : drop 0x1fddfbff4fedb8eedb5c09fffffffffffffff 107 = 0x1fddfbff4f6db8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node548 F lin

theorem color122node550 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4ffdb8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 104 (by decide) inv
  · have h : 0x1fddfbff4ffdb8eedb5c09fffffffffffffff &&& row width122 keeps122 104 =
        0x1bddfb7f4e94a8ecdb5c09fffef7fff7fffff := by decide +kernel
    rw [h]
    exact color122node522 F lin
  · have h : drop 0x1fddfbff4ffdb8eedb5c09fffffffffffffff 104 = 0x1fddfbff4fedb8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node549 F lin

theorem color122node551 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4fffb8eedb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 101 (by decide) inv
  · have h : 0x1fddfbff4fffb8eedb5c09fffffffffffffff &&& row width122 keeps122 101 =
        0x1f5dfbef4dda18ee9b5c09ffff6ffffefffff := by decide +kernel
    rw [h]
    exact color122node521 F lin
  · have h : drop 0x1fddfbff4fffb8eedb5c09fffffffffffffff 101 = 0x1fddfbff4ffdb8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node550 F lin

theorem color122node552 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4fffb8efdb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 84 (by decide) inv
  · have h : 0x1fddfbff4fffb8efdb5c09fffffffffffffff &&& row width122 keeps122 84 =
        0x1dddfbbf4ff7b8e1ca1c09fffffefbfbfffff := by decide +kernel
    rw [h]
    exact color122node516 F lin
  · have h : drop 0x1fddfbff4fffb8efdb5c09fffffffffffffff 84 = 0x1fddfbff4fffb8eedb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node551 F lin

theorem color122node553 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fddfbff4fffb8effb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 81 (by decide) inv
  · have h : 0x1fddfbff4fffb8effb5c09fffffffffffffff &&& row width122 keeps122 81 =
        0x1f9dfbf74ffeb8cd295c09ffffff77ff7ffff := by decide +kernel
    rw [h]
    exact color122node509 F lin
  · have h : drop 0x1fddfbff4fffb8effb5c09fffffffffffffff 81 = 0x1fddfbff4fffb8efdb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node552 F lin

theorem color122node554 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdfbff4fffb8effb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 137 (by decide) inv
  · have h : 0x1ffdfbff4fffb8effb5c09fffffffffffffff &&& row width122 keeps122 137 =
        0x1c3c3bfb4fff38efeb5c097bffffffffbffff := by decide +kernel
    rw [h]
    exact color122node500 F lin
  · have h : drop 0x1ffdfbff4fffb8effb5c09fffffffffffffff 137 = 0x1fddfbff4fffb8effb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node553 F lin

theorem color122node555 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdfbffcfffb8effb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 115 (by decide) inv
  · have h : 0x1ffdfbffcfffb8effb5c09fffffffffffffff &&& row width122 keeps122 115 =
        0x1ff9f37487ffa8eff95c09ffb7fffffff7fff := by decide +kernel
    rw [h]
    exact color122node493 F lin
  · have h : drop 0x1ffdfbffcfffb8effb5c09fffffffffffffff 115 = 0x1ffdfbff4fffb8effb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node554 F lin

theorem color122node556 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdfbffcffff8effb5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 98 (by decide) inv
  · have h : 0x1ffdfbffcffff8effb5c09fffffffffffffff &&& row width122 keeps122 98 =
        0x1fedfbfdcbbbc0eff35c01ffff9fffffdffff := by decide +kernel
    rw [h]
    exact color122node484 F lin
  · have h : drop 0x1ffdfbffcffff8effb5c09fffffffffffffff 98 = 0x1ffdfbffcfffb8effb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node555 F lin

theorem color122node557 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdfbffcffff8efff5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 78 (by decide) inv
  · have h : 0x1ffdfbffcffff8efff5c09fffffffffffffff &&& row width122 keeps122 78 =
        0x1ff5fbfecfffd8abb41c09ffffffafffeffff := by decide +kernel
    rw [h]
    exact color122node471 F lin
  · have h : drop 0x1ffdfbffcffff8efff5c09fffffffffffffff 78 = 0x1ffdfbffcffff8effb5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node556 F lin

theorem color122node558 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdffffcffff8efff5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 126 (by decide) inv
  · have h : 0x1ffdffffcffff8efff5c09fffffffffffffff &&& row width122 keeps122 126 =
        0x1ffdc7bb877ff8efff4009fdfbffffbffffff := by decide +kernel
    rw [h]
    exact color122node456 F lin
  · have h : drop 0x1ffdffffcffff8efff5c09fffffffffffffff 126 = 0x1ffdfbffcffff8efff5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node557 F lin

theorem color122node559 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdffffcffff9efff5c09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 92 (by decide) inv
  · have h : 0x1ffdffffcffff9efff5c09fffffffffffffff &&& row width122 keeps122 92 =
        0x1ffdbfffc66661efff5809fffff3ffffff7ff := by decide +kernel
    rw [h]
    exact color122node441 F lin
  · have h : drop 0x1ffdffffcffff9efff5c09fffffffffffffff 92 = 0x1ffdffffcffff8efff5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node558 F lin

theorem color122node560 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdffffcffff9efff5d09fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 68 (by decide) inv
  · have h : 0x1ffdffffcffff9efff5d09fffffffffffffff &&& row width122 keeps122 68 =
        0x15fd7ebfcfd7f9eaff1509ffffffffebfefff := by decide +kernel
    rw [h]
    exact color122node426 F lin
  · have h : drop 0x1ffdffffcffff9efff5d09fffffffffffffff 68 = 0x1ffdffffcffff9efff5c09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node559 F lin

theorem color122node561 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffdffffcffff9efff5d49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 66 (by decide) inv
  · have h : 0x1ffdffffcffff9efff5d49fffffffffffffff &&& row width122 keeps122 66 =
        0x1edcffdbcffb79ef6f4d41fffffffffdbdfff := by decide +kernel
    rw [h]
    exact color122node407 F lin
  · have h : drop 0x1ffdffffcffff9efff5d49fffffffffffffff 66 = 0x1ffdffffcffff9efff5d09fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node560 F lin

theorem color122node562 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffcffff9efff5d49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 133 (by decide) inv
  · have h : 0x1fffffffcffff9efff5d49fffffffffffffff &&& row width122 keeps122 133 =
        0x1dc23fff8ffff1effe5d41bbfffffffffbfff := by decide +kernel
    rw [h]
    exact color122node388 F lin
  · have h : drop 0x1fffffffcffff9efff5d49fffffffffffffff 133 = 0x1ffdffffcffff9efff5d49fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node561 F lin

theorem color122node563 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffcffff9ffff5d49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 88 (by decide) inv
  · have h : 0x1fffffffcffff9ffff5d49fffffffffffffff &&& row width122 keeps122 88 =
        0x1ffffbffcf7ff91eee0149fffffdfbbffffff := by decide +kernel
    rw [h]
    exact color122node369 F lin
  · have h : drop 0x1fffffffcffff9ffff5d49fffffffffffffff 88 = 0x1fffffffcffff9efff5d49fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node562 F lin

theorem color122node564 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffff9ffff5d49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 112 (by decide) inv
  · have h : 0x1fffffffdffff9ffff5d49fffffffffffffff &&& row width122 keeps122 112 =
        0x1fff6aaa97fff9ffff1449ffebfffffffefff := by decide +kernel
    rw [h]
    exact color122node346 F lin
  · have h : drop 0x1fffffffdffff9ffff5d49fffffffffffffff 112 = 0x1fffffffcffff9ffff5d49fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node563 F lin

theorem color122node565 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffffdffff5d49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 94 (by decide) inv
  · have h : 0x1fffffffdffffdffff5d49fffffffffffffff &&& row width122 keeps122 94 =
        0x1ffeffffdb3334ffff4d01ffffdbfffffdfff := by decide +kernel
    rw [h]
    exact color122node323 F lin
  · have h : drop 0x1fffffffdffffdffff5d49fffffffffffffff 94 = 0x1fffffffdffff9ffff5d49fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node564 F lin

theorem color122node566 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffffdffff5dc9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 67 (by decide) inv
  · have h : 0x1fffffffdffffdffff5dc9fffffffffffffff &&& row width122 keeps122 67 =
        0x19ffbf3fd7e7fcfcff58c9fffffffff3ff7ff := by decide +kernel
    rw [h]
    exact color122node300 F lin
  · have h : drop 0x1fffffffdffffdffff5dc9fffffffffffffff 67 = 0x1fffffffdffffdffff5d49fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node565 F lin

theorem color122node567 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffffdffffddc9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 75 (by decide) inv
  · have h : 0x1fffffffdffffdffffddc9fffffffffffffff &&& row width122 keeps122 75 =
        0x1ffeffffdffff966668d81ffffffdbfffdfff := by decide +kernel
    rw [h]
    exact color122node273 F lin
  · have h : drop 0x1fffffffdffffdffffddc9fffffffffffffff 75 = 0x1fffffffdffffdffff5dc9fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node566 F lin

theorem color122node568 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffffdffffddd9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 64 (by decide) inv
  · have h : 0x1fffffffdffffdffffddd9fffffffffffffff &&& row width122 keeps122 64 =
        0x1f9fbff3d7fe7cffcfd919ffffffffff3f7ff := by decide +kernel
    rw [h]
    exact color122node246 F lin
  · have h : drop 0x1fffffffdffffdffffddd9fffffffffffffff 64 = 0x1fffffffdffffdffffddc9fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node567 F lin

theorem color122node569 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffdffffdffffddddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 62 (by decide) inv
  · have h : 0x1fffffffdffffdffffddddfffffffffffffff &&& row width122 keeps122 62 =
        0x1ff57ffe8fffd5fffa94d5ffffffffffeafff := by decide +kernel
    rw [h]
    exact color122node219 F lin
  · have h : drop 0x1fffffffdffffdffffddddfffffffffffffff 62 = 0x1fffffffdffffdffffddd9fffffffffffffff := by decide +kernel
    rw [h]
    exact color122node568 F lin

theorem color122node570 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffffffffffffdffffddddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 113 (by decide) inv
  · have h : 0x1ffffffffffffdffffddddfffffffffffffff &&& row width122 keeps122 113 =
        0x1ffed999a7fff9ffff4d95ffdbfffffffdfff := by decide +kernel
    rw [h]
    exact color122node190 F lin
  · have h : drop 0x1ffffffffffffdffffddddfffffffffffffff 113 = 0x1fffffffdffffdffffddddfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node569 F lin

theorem color122node571 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffffffffffffddddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 93 (by decide) inv
  · have h : 0x1fffffffffffffffffddddfffffffffffffff &&& row width122 keeps122 93 =
        0x1fff7fffed5552ffff94d9ffffebfffffefff := by decide +kernel
    rw [h]
    exact color122node163 F lin
  · have h : drop 0x1fffffffffffffffffddddfffffffffffffff 93 = 0x1ffffffffffffdffffddddfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node570 F lin

theorem color122node572 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffffffffffffffffffdddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 73 (by decide) inv
  · have h : 0x1ffffffffffffffffffdddfffffffffffffff &&& row width122 keeps122 73 =
        0x1fffbffff7fffecccc394dfffffff3ffff7ff := by decide +kernel
    rw [h]
    exact color122node134 F lin
  · have h : drop 0x1ffffffffffffffffffdddfffffffffffffff 73 = 0x1fffffffffffffffffddddfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node571 F lin

theorem color122node573 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1fffffffffffffffffffddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 69 (by decide) inv
  · have h : 0x1fffffffffffffffffffddfffffffffffffff &&& row width122 keeps122 69 =
        0xdfefdbfdfb7fbf6ff6e15ffffffffdbfdfff := by decide +kernel
    rw [h]
    exact color122node101 F lin
  · have h : drop 0x1fffffffffffffffffffddfffffffffffffff 69 = 0x1ffffffffffffffffffdddfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node572 F lin

theorem color122node574 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffffffffffffffffffffdfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 65 (by decide) inv
  · have h : 0x1ffffffffffffffffffffdfffffffffffffff &&& row width122 keeps122 65 =
        0x1f5f7febeffd7dffafb6a9fffffffffebefff := by decide +kernel
    rw [h]
    exact color122node68 F lin
  · have h : drop 0x1ffffffffffffffffffffdfffffffffffffff 65 = 0x1fffffffffffffffffffddfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node573 F lin

theorem color122node575 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active122 0x1ffffffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab122 61 (by decide) inv
  · have h : 0x1ffffffffffffffffffffffffffffffffffff &&& row width122 keeps122 61 =
        0x1ff9bfff37ffe6fffcdb63fffffffffff37ff := by decide +kernel
    rw [h]
    exact color122node35 F lin
  · have h : drop 0x1ffffffffffffffffffffffffffffffffffff 61 = 0x1ffffffffffffffffffffdfffffffffffffff := by decide +kernel
    rw [h]
    exact color122node574 F lin

end EFLM33Root22
