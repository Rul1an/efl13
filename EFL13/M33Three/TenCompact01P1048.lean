module
public meta import EFL13.M33Three.TenPlanDecoder
public import EFL13.Quick.TenPalette
public import EFL13.Quick.TenBlock
public import EFL13.Quick.TenRow
public import EFL13.M33Three.QuartetRestricted
public import EFL13.M33Three.FastPalette
public import EFL13.M33Three.PackedInk
public import EFL13.M33Three.TrianglePlanes
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace EFL13M33Three.TenCompact01P1048
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 770, 1048, 3073, 6146]
def xs : Array Nat := #[2060, 4108, 2068, 4116, 2084, 4132, 1092, 2116, 4164, 1156, 2180, 4228, 1284, 2308, 4356, 1540, 2564, 4612, 5124, 2088, 4136, 2096, 4144, 5152, 5184, 5248, 5376, 5632]
tenPlans 0xb005402901440a1040c10610284145012408a0430244112085048422210909044422111204882480a205201880c 0x300540090044021010408104042011004800b00540090044021010408104042010c005002401100840418202100860428012008804202081020804300140090044021010408083041400900440210104060028012008804201800a004802201080500240110060028012007 0x34650a9c18270ca9862b9213c85a4581a72b8160ba3429c76b70c54537a1254960 0x6d0ddd4d5d6d9ddd7bdd969dd1d4 0x1928a467035382764ba57a210c6803b9a64145391b70b1586832a72715a04693b2 0xdd99ddddddc57bc6c7dccdcc70d9 0x36219a045781b84529a67523bc4a0345a186b6924370a17587829138164b750b32 0xdd6dbdddddcc8ccdc6dacdccbdd0 0xc03b5649a72104a9872b92735ca87281564b816a5034cb196720ca0932a1388475 0xdd0d44dddddd4dd2ddd6bdd31d82 0x37219a045861645b29a75832bc46079413a8b3952670a26188715467315ba30b42 0xdddabdddddccaccd9c4ccdccb9d0 0x1a50463b78273954062a421cb059c087a12b8167543a2937652b374ac891389460 0xdad63ddddddd6daddbd6d3ccb69d 0x9a740632b8c7065a8b1392130c5bc3815a2b81905734c92a6b70c24765a1389460 0xda1dd243d5d244ddddddc5dd1bb3 0x1823a49056734865ab2997215ca60761a3585962b41041938238b78703b75914a2 0xbdbddddd78ccdc8accdbcac0d7dd 0x195386702a43269ab7546a125c870749a3185b28971042a36137586803a95bb462 0xbdb9dddd8dcc6c4dccd6cdc0ddbd 0x197a46c0582730a4852b42130c5bc086a12b8b17493529376720c94935a138a760 0x9ad3dbdb9ddd4d954bd6cd3bdbdb 0x19340675a82709a8cb236013bc4ac821a75bb1865a3459376a70c549620138b469 0x9dd9bd4dddd55dd00ddcddd6ddb2 0x1a895b3076270ca6892b4210cb596c3ba129015784346897b725c84092a351a460 0x8addc44ddd8d54bddd1cddd8d3dd 0x5a690b37182904a6832b42130c57c281579b817b0634c9376a25c9492b51a8a460 0x4adbd4dddddd4d45db5ccd3dd1db 0x175046cba8390ca4862b6215ac3b9c81a72b8135b4a209376b70ca469271385410 0xd24ddddddd2d6dd4dad6d39dd6a5 0x1837962a05432ba58679a9125c760691b5475462831034287b31a87a04915863b2 0x8dbddddddbc4dcbdbcbcc7c0dddd 0x193406c5a82705a9862462130c54c5a1782b816b093c29376724b8493ba1386510 0x9dddd5ddd8d4dddd74dbb5c3ddad 0x1734b6c0a8596ca78b2442130c5b9c81572b81675a3429376ba0c54937a138b460 0xd2ddddd9dd26dddadd56ddd3dddd 0x1359b6c2a80705a9362b42109c68c281a73b8a6b043459376271c54807a1389462 0x4dd3d44d8d5d645d7addbddbddad 0x1a39b6c50829647a802b42130c58c0b9a725816b5734593a6278c94a3711389460 0x4addd4dddd864747ddd6cdd3dddd 0x1a4b06c538240a79862369137c50ca81b7958160573c59b46b702a4902a138a46b 0xdbddddd9dd9367ddd3d6d5c3d6dd 0x1a3846cb072709a3852b9210bc54c5812764b160543c293865742a4937a138ab60 0xaadddd49d5db974d7dd9bdcddddd 0x173946c0b8a467598b239213085bc085a72b81645a32a9376470ca31b791259460 0xd2d6cddd2526ddad4dd6c5dddddd 0x1a7059cb682934a6802b42130c58c081a92b8165b7349236bb70c54537a138a410 0x4adad4dd5ddd4d7dddd9cd3ddd8d 0x1a362bc9587903a6852b4213bc57c91627ab8907b414503767a0c54132a1389460 0x4addd44ddd8d54452bd8cddddbd2 0x1a3b06c5892c048b562342196b589c81a725a1875634b9376320c74902a1384a6b 0x4dda74dd9adddddd785da5dddd8d 0x1a590634bc2907a48b2342130c58c891a36bb160843c49576b70825927a138a460 0xdadadd5dddd6d9d573d8d5cddbbd 0x1a3076c8b5270ac9862b42135c6bc681a729816957340b39ab70c52937a135a460 0x4ddad449dd5b444d5d9ddd4384dd 0x7a3906c5b82c04ab862342b36159c981a72b8170563452376270c5b94a0938a461 0x4a0adddd9dd05ddd0d7dbd43d9bd 0x9b1056c7482751a086cb4213906ac083279b8b6a54342c37615ac24b07a1382165 0xdd53cd4dddad6d4ddbddd3dddbd2 0x4a3726cb58970ca9832b42130c9b9c81a72b0168b43459376b70c54937a125a160 0xda1adddd2dd65d558bd6dddd115d 0x1a3647509c2407563c2b9013cb58ca81562b81ba593c293769204b4867a138a410 0xddd7d0d88d3d2d9ddb7dd5d3ddca 0x1a30b7c958290c5683244b13085c9c81572b8157463420376b20c54937aba1ab60 0xaaa7d4dddddd26ddd71ddddd9bda 0x1a34b6c0982c0ba3862949176b52c589a72b8107563429376b20c95137a138a460 0x3ad7d55dd5dd44bd77ddd5d4d4dd 0x1a3956c0b8270ac9852b9b130c25c851276b016854342b376b70c24937a1a9a460 0xadaad44dddd699447dd89dd3d5dd 0x1a7856c0b32b0c798a2692130c57ac81b325b065143429086b7ac54579a1389460 0x9dadd44d5ad6d4443ddddd3ddabd 0x193047c5b82754a9862b41032c5ac8a1072bb8675a3c59376b21654037a1389460 0x99dd9ddd0ddd4a4d4dd6d6c3dbdd 0x1a345962b87907a65b234213c65bc8a1576bb180593429376b70c54907a138a412 0xda0dcd4ddddd44dddd78cd03dbbd 0x1a78b6c054270ca9832b92134b50ac815623513407b029368b7ac5a90761288419 0x98d3cdd9da4bdddd46d4dcddd3dd 0x193506b7a8270ca9852b4a130c5b9c81a72b81706434593762b0c5496ca3281450 0x4dddd44bd9dd54badbdc9dd6d3ab 0x1a3b09c768270c568a2b94130c5ba281574b87605934b9376210c54937a238a410 0xd4aad44d9544dd9ddd1dbdd3db6b 0x195406cb78270ca9856b42130a5ca782c16b8160573459326b70c54937a1384bc0 0x99d3dd4dd9ddddbddbda9d33ddd4 0x1a59c670842704a9652b4218c659c831a72b018b563459376b20c54932a138a410 0xdadad7ddddddd9dddbddc833dd8d 0x147096c5b82705a9863b96130c52c381256b819b2a3c20746b70254a3751389460 0x44d3dd4add7ddadddb5d2dcddddd 0xba495601c82704c956219213cb58c8a6512b0187563429376b20c54731aa3c9460 0x4aa3ddd7dd4ddd467dd8dd33dadd 0x7496c1280b39a4865b12120b857c543672c8180cb37a9376b70c59a341c1649460 0xd6d4dabd3abada33d8652dbd82ad 0x79a6c2184b5150894b3ab206357c943672c8185cb34a2376b70c54908ac1629860 0xad9d3db1dddcd3a7d6d2ddb4da4a 0x7956c1482a31a4592b3c2306b58c943671b8185cb72a8276b70c54903ac1349860 0xdd9d4dd40abc2a47d6dddd42adad 0x36219a045781b84529a67523bc4a0345a186b6924370a17587829138164b750b32 0xdd6d00ddddcc8ccdd6ddc9dcb6d6 0x36219a045781b84529a67523bc4a0345a186b6924370a17587829138164b750b32 0xdd6db0dddddddcddccddd9ddbdd0 0x1a7b48c0539409a5762c92130c58c8415a26018764a259376ba06749a23138b410 0x7bdd6d6d7d2dd395dc78c6ddddd8 0x1a7b48c0539409a5762c92130c58c8415a26018764a259376ba06749a23138b410 0xd2dddd6d7ddddddddc78d6dddddb 0x3a1296054871cb8752a496243c75073a425645913a801a63c2b19887b646730b52 0xbdba00dddd1ddcd7dddd9dddd68d 0xc03b5649a72104a9872b92735ca87281564b816a5034cb196720ca0932a1388475 0xdd0d44ddddddddd2dddddddd1ddb 0x1a50463b78273954062a421cb059c087a12b8167543a2937652b374ac891389460 0xdaddddddddddddbdddddd3dddd8d 0x9a740632b8c7065a8b1392130c5bc3815a2b81905734c92a6b70c24765a1389460 0xd416d2d38dd244ddddddc5dd1bbd 0x107642cba8570ca4892b42139c5a9c86a52b8145ba3952376b70c50137a1389460 0xdd0d9ddd2ddddddddbddd6d3d68d 0x3a12980456715a4627b894527c380378a2b669531780b27a131a54961a40b54932 0xdbdb0d90d6bcbccdc8dccdcc6dd8 0x163b57092a832796ba458a124c970a5769144952631023876a13488163904bb5a2 0xdbddddd0ddcddd8ddddddddddddd 0x17a946c0b82904a285cb4a13025bc581692b815b763c29376b70454697a138a450 0x7dddccdd6ddddd6dddddd3dddd8d 0x1a49c670582705a4362b96130c52c681572b018ab439b2378270c5496ac138a460 0x4dddddd59dddd9ddddddd3dddb8d 0x1a8247b6035326b947a898120c76034a56b15a3b147089267613582715903a94b2 0x9dadbd4dddcc7cc4cddd55cddd98 0x1963a8b2054324795ab678120ca6053a9481652791a09324861ab78134705b7382 0x7dddbd8d5dc8dddddd4ddbcdd056 0x5a690b37182904a6832b42130c57c281579b817b0634c9376a25c9492b51a8a460 0x6dddd4ddddddddddddddd3dddddb 0xc734095b182903a68724421bc05a9681a72b8165ba742937b02ac54937a1386450 0x3ddddbdd8ddddadddddddddddddd 0x1a7906cb582965ca402b42137c5bca83592b8167043429376027c58b9a113aa460 0x4a0ddd45ddd6d4bdd7ddd3dddddd 0x372198045a61578496abb6538c4a0496318735b249802a617ab261173547950b32 0xdd9dd0dd9da5dacddbdddddcdddd 0x1a39b6c50829647a802b42130c58c0b9a725816b5734593a6278c94a3711389460 0xdaddd4dddd8dddddddddd5d3dddd 0x1a4b06c538240a79862369137c50ca81b7958160573c59b46b702a4902a138a46b 0xdddd7ddddd9dddddddddd2d3dddd 0x1a4b06c538270cab892324130c5ba5817b69816057343b726a20c949b75138a460 0xddd6dd49dd43ddd4ddddd5dddddd 0x1a3846cb072709a3852b9210bc54c5812764b160543c293865742a4937a138ab60 0xddd6dd4dddd66d9ddd8dddcddddd 0x1b7409c5a2690ca68725421306ac9c81a56b5160b834b93762b0ca4735a1389410 0x7d83dd4cdd2dddd82d7d5ddd2ddd 0x1b7409c5a2690ca68725421306ac9c81a56b5160b834b93762b0ca4735a1389410 0xdd8ddddcdddddddadddd5ddddddd 0x413096cba82b07a3692c623a4859c581a72981b54a3c21b76720450538a6349160 0xd0ddcd955ddddddddd7dddddbcdc 0x9a3406cb582706a8532b42130c5bc891a76b5180b93429376b70c54937a128a460 0xdddddd4dddddddd9dddddddd1dd2 0x4a39b7c5162907a683cb46130b58c891a62b3a28041459276b08c54937a127a350 0xdddd0dddddd2d9dddddddcdddddd 0x1a3647509c2407563c2b9013cb58ca81562b81ba593c293769204b4867a138a410 0xd6ddddd8ddddddddddddd3ddddda 0x1a30b7c958290c5683244b13085c9c81572b8157463420376b20c54937aba1ab60 0x4dd7dddcddddddd6d71ddddd9dda 0x1a47b96538295ca6872b2403cb589180a73b81a0563739c26b204549175c38a460 0xdd0dd6dd2dddddddddd9dddddddd 0x16784a09235325796a848a125c97035b69a1b792314025a68314868174a03bb562 0xddddddd0dddddddddd9cdddddddb 0x79a6c2184b5150894b3ab206357c943672c8185cb34a2376b70c54908ac1629860 0xdd0ddd4ddddddda2ddddddbdddda 0x5746c91ab202a7b4c06313ab5946296057b30a94c1b54327827103b3a7661c5049 0x83cddd83dddddd1dcdddd0d82dd8 0x5746c91ab202a7b4c06313ab5946296057b30a94c1b54327827103b3a7661c5049 0xddddddd3dd8dddddddddd0dcdddd 0xc1a978526b476059b4a84a2bc9567bc9052365432cb1a8c40674a2107826ac1b89 0x1ddddd1ddddddd8dddddd03dbdd3 0x5961bc8a72320c4678b1c873b5a6ba71938595a3607162c38208b9c053961b92ac 0xdd0ddd70ddddd2ddd3ddd4dd4dd1 0x5961bc8a72320c4678b1c873b5a6ba71938595a3607162c38208b9c053961b92ac 0xddddddd4dd2dddd0ddddddddddd1
theorem inkColumns (i : Fin 28) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<28)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<28)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 28 at i
  fin_cases i
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨0,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨1,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨2,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨3,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨4,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨5,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨6,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨7,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨8,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨9,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨10,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨11,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨12,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨13,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨14,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨15,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨16,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨17,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨18,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨19,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨20,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨21,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨22,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨23,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨24,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨25,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨26,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨27,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 28 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582799027384848,#[0, 1, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8, 15, 16, 17, 12, 13, 14, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26]⟩,
⟨3582799278981648,#[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 12, 13, 14, 18, 21, 22, 19, 20, 23, 24, 25, 27, 26]⟩,
⟨3582863451832848,#[2, 3, 0, 1, 4, 5, 9, 10, 11, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 21, 22, 19, 20, 23, 25, 24, 26, 27]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 28 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1048) (decoded [7, 193, 770, 3073, 6146])) (decoded [1092, 1156, 1284, 1540, 2060, 2068, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [1092, 1156, 1284, 1540, 2060, 2068, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 1048) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P1048
