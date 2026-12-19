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
namespace EFL13M33Three.TenCompact03P1036
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 1036, 1538, 3073, 6146]
def xs : Array Nat := #[52, 84, 2068, 100, 2084, 2116, 644, 2180, 4228, 772, 2308, 4356, 2564, 4612, 56, 88, 104, 2568, 4616, 112, 2576, 4624, 5136, 2592, 4640, 5152, 2624, 4672, 5184, 2688, 4736, 5248, 2816, 4864, 5376]
tenPlans 0x5402600b00a404a0150144092029028412205105042420a10038482141006802c00e2408a0488224106090844420a1108882403220500a8034 0x300540090044021010408104042011004800b00540090044021010408104042010c0450024011008404102060c00500240110084041020410086042801200880420208102060028012008804202080c0050024011008404101800a004802201080600280120088028012007 0x1a7345c908295ca4372bb2137659ca80364b01874a2059376b19c84b29ac123460 0xdd54ddd7dcd86d0dddddd76dc68d6ddd7dd 0x1a7342c0b8670ca4892b29c3b654185a39cba180679726386b71c54923ac753410 0x9dd4d0dd0d550dddb3ddd9bd6443d4ddd14 0x1b7358c0a4296ca4052b241376c9ca81b30b2187a69320676b10c7a9254379c468 0xd9dd5ddd4bd80d5bddddd43dd94dddbd7dd 0x1b7346c5a82405a9873b2973601ac8b153914280c7032b681a72b549057c96346a 0x9d6d4cd6dcddbddadddcd7ddbd4662dd7d4 0xa18625349724731b69a36c71809a602578053124a947182a083b497286ab45631 0xdbccbddccdcbdcccc5cccccccc68dccc6cc 0x1a6054c9b8290ca7862b241360c9c857314b21876a6320970b1ac5492b7a351460 0xddddda3dddd5d7ddb39dadbddd84d7da3d4 0xa198624357248395b76354b970795602a8013642a7125b60a84238a7b41395c61 0xcbcacc6cccccccbcbddddcacccbcaccdccc 0x1a8456b90c270c94862b9263c053c561b74b91876a23a1477ba0c149a20c253468 0x433d80385bddddd7d2ddd7ddd3d9ddadddd 0x1b430a9258c705a9c62b2c1369a6c83a179b4180975879460b76c14b25ac135460 0xd650dddd86d3dd005d7dd7bdddd4cdc2ddd 0x1073b695a8270594362b9643ca54c8513ab19280c728073607b1c5416bac239460 0xd4d4ccd68c7ddd67d2dbd7acb4dda4ddb74 0xa1972435681a356892434205bc6982405705b27814c8316971ab31a37660a5942 0x9caabadccdddbccdddddddd9dddd9dd99d0 0x6b7401a938c40359872b3017c6a9c8b254aba187c242a6376b02c549057c103419 0xdddddcd1dddd92dd5ddbd7ddc68dddd61dd 0xa15926437824a7b398638670b9985260a7067143231254a9a18c48ab457053b61 0xcbccbcdd5ccc4ccdccddcccccddccdcdd0c 0x1a79064b3c240359862bb013c954c851a69b26871a43a627a710c50b791c423408 0xdd3ddc68dd5ddddd32bddddc3ddd2b7addd 0x1a7406c9b82c03698a2b2913605ac1b5364b2180c7432a780b7ac5492a7c361460 0x4ddddd3d9dd8d95d3dd7d8d4d6d799dddd4 0x14b602c9a73c0596872b2a13769768951c4b91832042a5370b7ac54b65ac132468 0x4dd0ddd8ddd3d500a00ddd0d4c03cad0d14 0x1a6302c5b8470c893a2b29130655c8b9371ba18047457a366b70c54928ac132469 0x965dddddddddd9addd7dd7dd44ddddd6a0d 0x1b794320a8c705a4962b201ac946c985b34b8123c70379686b72c5450bac138019 0xd6dddc3ddd78d5ddad7dd73dca6addddd1d 0x6a75b03928c40ca9285bb203c699148ca62386174a6954c77b12c54b05a3a20061 0xd50d11a4d13dd7d7d51dd734bd8dddd77ad 0x14b9062578370ca9862b92bac014c85137213785a643296717b2c5b04a9c934460 0xdb0dca660cd5da6da30ddddaca8d6d4dddd 0xa1745362981a23b97853b825466942058708a93146127a57a1093804b6b315a42 0xbc6cbccc4cccdccccccccbcc5cbcbb4cccc 0x13b96570a8c705a4862b9210cb56ca5174847183ca23509769b3c1492baca23460 0x2b06bcddddd0ddddd2ddd4ddc68bd3d66dd 0x1a7b06c93827054986bc92b3401358b1a64ca1409812a7360b24c53975ac278460 0xd73d5d67d4cddddddaddddcbd683ddd72bd 0x103b52c9a67c05b48627a7236156c8b57424a183c267a13907b9c54925acb03468 0xbd00d0d8dd3d99ddddddd4ddddd3d9dddd2 0x176350c9a82405a9862bb2130a54c823179ba180c74309686b72c15b49ac127460 0xd4575addd7dd9d35ad7ddd7dcdda79dddd4 0x1a4386c9b20407a3862b92c0713a286517cb4185c61304652b79c5490baca37068 0xd30ddd6d37ddd552bdddd7bdcddd79ddda4 0x1a5046c978270594862b29186054cab1369b718ac635a6272b09c5793a4c453b80 0x3ddddcddacb0ddd2730dd8ddcd8ddd3ddd7 0x1b7346c0a82c06a9372452930619c8ba324b4185ca1520672b70c54976ac531469 0xd969ddd68ddbdddddddd9dd3dd8a6d3d5dd 0x14b05ac9632703ac862b921360a6c85a374b4185c79370622b7165490bac253418 0xddd4ddd80cd5ddddb27bd7dd9dd4ddd0d14 0x146972c5a8b735a4862b9213b05ac014b7541083c79320686b7ac87925ac3a1460 0xd6dddc300cd80dddd2dd98d9cddbd4dd9dd 0x153b46c0a8790c75863b2a1c0746c851b74841392723a0969b70a1426bac59256c 0x5d05dd63ddddddddad7dd3a22d9b9dddddd 0x143056c9b82c057436aba213b054c851279ba183c728a0690b79c149a27c253460 0xddd43d668ddd9d6db2d7d7bdd4dd693d2d4 0x1a27506943870594362b9243b086ca81754b9180ca60a127c7b18525a49c453360 0xddd5ccd2abd3dbd7dddbd3b7cd3dddadb7d 0x10356bc9a82706a982cb2c934619c8a1564b41837a135247607ac570259bc3a460 0xd00d0bbd4ddddddd5ddb3b7d744ddb2ddd 0x3a7956c0182c04a9875b2013b67ac815b49b1783564620370b2ac54925ac1a3460 0xddd5ddd6dbd1ddddbddd946ddd8d3d2d1dd 0x1a7046c5329709a4862b46102955ca31b62b3187ca2506377b19c54906ac723048 0xdd9d8cd8dbd3addbbdddddd2cd43d4bddd4 0x1a3459c7b82905a48c2b20135679c871a64b7123c62306476b50c14029a9a834c5 0x4d5d5daddcd76ddbbdd5d368d98dddbddad 0x1073425ab69c05a4962b92134b86c8b1342b9180c7502978607ab17a3c8c935460 0xdd5dcad88d5daaddd3dcdddcd467dd3dddd 0x1a795620b8470c69832b9213c45bc84a3628a160754329a70b72c5569bac189a10 0xdddd506ddc7407ad3d77ddd3cddacddd31d 0x1a7356c0b84705a48c2b92136b44cb56132b918ac603296721ca58407ba79a3360 0x270ddad7dcd80d6dddd7d83ddd86ddd7919 0x54b306c9a7270c498623291360bac851394b41270623a567b71ac54029ac8b3461 0xdda1ddd60cddd167dd0dd7ddcdd4cadddd4 0x1b765039a82405ac862b9213c754c8b53619a01bc74620389b12654712aca38460 0x64dbca07dcdddd0da27dd7d8d4d3d7dddd4 0x1a7506c9b3490c74862bb2136054c852361ba1879623a9457b10c54029ac137468 0x2d0dddd8dcd5d9dbd3ddd7d3c9d76db7ddd 0x107346c9b8240c598a2bb21c76aa6825341b4180972309780b73a54569ac137460 0x3acdd6dd9dcd99dbd3ddddddc9d7c36dd1d 0x147506c9a82c64598a2b20a396531850ba4ba187c94329767b12c5406bac173460 0xd33ddd3d9dcdd90dbd0ddddd4c87d9d2dd4 0x107346c9a82705a482c9241c63b6c8ba349b9180c7205936301ab54529a76c1460 0xdd6d7dd7ddbb9dddd3d777dddd83ddd76dd 0x183546b9a7290ca7852b241c6a59c851b64ba170360328954b329509c7ac483460 0x8dddcacd7bddddddadddd76d3d7a6d824dd 0x3419a5602872a4681790038791b5742369802ab176135429b906a3875c4a426851 0xcc5cbb5cc6ddcccdcc0cdcd8ccdddc5dccd 0x1a7305c9b82406a9872392137655c8ba36184901ca2359471ba7c64026ac123470 0xd750dcdd0cdb6dddd20dd6ddcd4a49ddddd 0x1b795640ac270c49852b2a13c655a831b94b4183670798365b7ac1290bac4a3468 0x9dcdda38d436d7d2ddd7d7dd66c3dadddd2 0x7a96c1482b5ca4862b9513b2058c586072b1052ba93a4076b7ac549c18716c3460 0x6d4d9dd9d433a00933dad93d4ddd2d1ddd9 0x7496c1582b0c518a2b9413a6758a086472b5289c0b341b76b75c09ca193063246a 0x4adac04dddd6dddd33dda95d0ddd24dd6dd 0x79a6c1582b349a8026b513b67580483752b574bc92210376b4ac599068c13c2460 0xd0dca9dddda3da6dd9aa9addaddd4cdd33a 0x7936ca480b5ca5162b941342758c506472b81024799b03a637bc54a598113c9260 0x6dadddad0dddd8ddd9dda2db5dd126dc3dd 0x3a7456c0b8140ca9862bb2130756c851349b018739439068ba1c754972ac253460 0x2ddd2d62ddd5dd1bd2dadddddadad97db2d 0x165308c9ba490ca4862ba013b754c96b372b5187266529472c10b74039aa130468 0xdddddd88dddd75ddd3dadd72cdddcd3d6cd 0x10764a93b8c403a9762b5213c9aac481392b8150c72609380b71c5452bac7a8460 0x2ddddddddddddd6dddddddddc94ddddd6d2 0x1b7346c5a82405a9873b2973601ac8b153914280c7032b681a72b549057c96346a 0x9ddddddddddddddaddddd7ddddddddddbdd 0xa18625349724731b69a36c71809a602578053124a947182a083b497286ab45631 0xbbccbddcc5dbdcdcb5cccddcdc65dcdc6dd 0x5a7924c038640ca96827921307b4cab1562b0136a76340988b7c155942ac2a9410 0xddd1dddddcbdd11ddd7dd838dddddd7dd25 0x1a630b7c892b05a986232017c969c85137464187cb32b947601ac54b093523aa08 0x3dd5dadbda5ddddddddd4d7dcd54dddad2d 0x1a6054c9b8290ca7862b241360c9c857314b21876a6320970b1ac5492b7a351460 0xdddddddddaddd7dddd9dddbddd5ddddd3dd 0x3c7946b0a8190a64852b201b367438cb56ab7123c620a897a903c549257c183160 0x59d5dddd1ddcd7dd5ddd4dd8c45d94da114 0xa198624357248395b76354b970795602a8013642a7125b60a84238a7b41395c61 0xddc8cd6cddcdcdbcbddddda9ddbdaddcdd8 0x1073b695a8270594362b9643ca54c8513ab19280c728073607b1c5416bac239460 0xdddbcddd8c7ddd67d2dbdddcdad9d4ddd74 0x1073b695a8270594362b9643ca54c8513ab19280c728073607b1c5416bac239460 0xddd4dddd8d7ddd67dddbd7dcd4d9ddddddd 0xa1972435681a356892434205bc6982405705b27814c8316971ab31a37660a5942 0xddd7dadddddddcdddbddddd9dd7dddd99d0 0x193046c5a824a69507232a1376b9c1b0578b4183c723a0688b7ac94925ac193460 0xd6d4cd6ddbb5ddddd8dd7ddd94965dddd2 0x417a2653982a436b917381a97c968204570513ab245b7287190b3803a42a46651 0xdccdccdc86cc5cccbddd8d5b4b9d66dddd8 0x168920c5a43704a286b3b2139486c14a372b8105ca9384076b7ac57025ac139216 0xd9dddd0ddddd55dbd96dd799d7d55ddddb2 0x1a7406c9b82c03698a2b2913605ac1b5364b2180c7432a780b7ac5492a7c361460 0xdddddd3d9dddd5ddddd7ddddd6d7dddddd4 0x1a704639c8240ca9862727139cb6c8b1349b41a5982659370b1ac547c5a0237460 0xdddddd6dddbddddddd7ddd5ddd8dddddddd 0x1a7506b9382703a4869b2843c016c891ba4b91a047125836a27cb545036c7834a9 0x5534cc6d0b7d9ddd3d72dd5426dd3cd0627 0x1a6302c5b8470c893a2b29130655c8b9371ba18047457a366b70c54928ac132469 0xdd5ddddddcddd9dddd7dd6ddd4ddddd6add 0xa1945263871a8326b59352b09c79450268061243a17a856a8079339b841475b62 0xdc74cdbc4dcc6cccdaadd1ddddddd7da4dd 0xa1945263871a8326b59352b09c79450268061243a17a856a8079339b841475b62 0xdbdddddcddcc6dbdddadd1ddddddddda4dd 0x14b37509a8274ca9860b20639b1ac861309b412567125938c0726a4b753ca3846c 0xddddd45ddd6dddddd3b7ddd6ddddd2dddd4 0x41973652a82a3641879318a7bc59206487078a62c53214ab180969a5240743b51 0x4b5dccdcc6cc5ccddddd9bbb3bb6bd5bddd 0x41973652a82a3641879318a7bc59206487078a62c53214ab180969a5240743b51 0x4dbdcbdcc6cdbccddddd9ddbdddbdd5dddd 0xa1745362981a23b97853b825466942058708a93146127a57a1093804b6b315a42 0xbc6dbccd4dccccdccdcccbdc5cbcbdd77dd 0x1479068bac2b0c746923a2937056c8b51434a1837b13ab629270c54025ac137468 0xd90ddd3d88ddd55dd29dcdd9ddddddd99dd 0x1a4386c9b20407a3862b92c0713a286517cb4185c61304652b79c5490baca37068 0xdd08dd6d37ddd5d2dddddddddddddd5ddad 0x1a5046c978270594862b29186054cab1369b718ac635a6272b09c5793a4c453b80 0xddd4ddddadbdddd2d30dddddddddddddddd 0x1b7346c0a82c06a9372452930619c8ba324b4185ca1520672b70c54976ac531469 0xd704ddd6dddddddddddb9dd3dd8a6d3d5bd 0x3a1890542671a4867590057398c9456237802c1a36b2315a8a7194b4a130976b52 0xbbbdccdccddd4c2ddd8d0bb8d7684d08ddb 0xa1692354872453ba176318674ba7526098094b3281625a480a374910b587a3261 0xdcc9bcddbccd5ccdccdc9d4c5ddcddccccd 0x41896235a72a37469183c187a99650427801b2657b853429702a31a34580b6c41 0x4dadda6d5dcddccdbbd7dbba5dac6c6ccdc 0x1a27506943870594362b9243b086ca81754b9180ca60a127c7b18525a49c453360 0xddd5dcdda6d3dbd2ddddddd3d63dddad6dd 0x3a1764205982489b71a506513bc9a562387025314a814732a706939b0848a65461 0x7ccddd4cbdc6bdcddddd9bdbdbbdb60dd7d 0x307946c5a82b0c54861724136755c8b13498a1073b93a06702b1c549a57cb93460 0xddd1ddd7dcbdd162add2ddd9cdd267adddd 0x41972356a82a3461795315b7ac8945206707a45261b638208a3959248610b3741 0x9cbddabddddcdcdcbbd8ddbbdb789ddd7d9 0x10435629a8740ca7352bb213c659c81a362b0847a52409379b14c57b06ac283469 0xdddddddddddd9d5dd0d1dddddd8dd7dddd7 0xa1596243781a4c23b75382479c960452870ab2617b58a41971385180a60a63b42 0x5cdddd6cddcddcbddd9dddddd9dd6dd9bdd 0x1b795640ac270c49852b2a13c655a831b94b4183670798365b7ac1290bac4a3468 0xddddddd6dd330dd2d0d7dddddddddadddd2 0x7a96c1482b5ca4862b9513b2058c586072b1052ba93a4076b7ac549c18716c3460 0x6ddddddddd4dadd9dddddd3dddddddddddd 0x97a41852b03a75261b83b0852693018942592a87b1b4c6a39734a03076ba541528 0x46d1d7cc6ccd6dddc4dd06d6d6ddd41dddd 0x3a18025b4760a94c2756b578c4375436c82ab63201318b26756a0908ba4a12c715 0xdd9ddd2ddc9d99ddcddd098cddd49dbd11d 0x384ab1729c579b68412ac9521b3105b368a342c875c971483a796b8c5a65649b42 0x6dddd0dd5d7d02d0620a0dd0d1ba0d501dd 0x4a0cb7182358c20ba539b096c749524a183143ba58a8372c598c3009b72c1245ba 0xdd79d6d7d16dd66dd6dd0dddd7dddddd11d 0x4a0cb7182358c20ba539b096c749524a183143ba58a8372c598c3009b72c1245ba 0xddddddd7dd6dddddd1dd0dddd6dd6ddd11d 0x59c60ba7283602748ab3a3b14c5b953162758791c0318a62627a9c5c9b20b64391 0xd4d0d91dd4d8d11dddd0ddd4c447d49dddd 0x408a621c9b7b598c362ac675234ba79130458421c03c9b21b461a90586aa5b88c3 0xaddd6d5271dd3d1032dd0d0ddd6d0d7d6dd 0x308a74652c9c08b759129581a232c631a473c94671a469122389057c8b10ac8746 0xddd0dd1d66d5d1dddadb0ddddddd5d5dabd 0x5496acb7231c12473ab66b59a87ac37b405705c193b9632142658a0c1265493a9b 0x4ddd88dddd8d8d1d2ddd0ddddaa82dd1add 0x5496acb7231c12473ab66b59a87ac37b405705c193b9632142658a0c1265493a9b 0x4d2ddddddddddddd8ddd0dddddddddd1ddd 0x38c015b4697c950468270b264934b387165619378c8354c772cb90c05a1b16a584 0xddadd95ddd2dddddd1dd0dddaddaadddd2d 0x3c78b4120690492bc7589172453b83a6c5265347c01934057069c882b6591bc1b4 0xdddaddaddd1a5d600dda8ddadda20dd71dd 0xca54613289746789253a30c8962a0c18749265c981a7315407432546ca8a19b5c6 0xddbdddbbbdd2d2d0db0dddbddd9dddbd17d 0xc8a19b7403501973ba25471c3ba03725cb84a583c22ac5808041596941c7293817 0xdd69dd6ddd2ddd10dddd6d6dd69ddd4dddd 0x308a9b5427cb9c8a71457421a8c0c213ba435b971274a1b58c9346039c252b7a80 0xdd6ddddd2d1dddd0dddd0dddddddddd82dd 0x958107a236c160c2875ac6487a947a35019a39c728519236614c0b0c4526834a87 0xddd4ddddddddd2ddddd1dddddddddddddd0 0xb0758629c3ac80329a5698a352bac43b2569b436c25b6024c0a97887a6147c5830 0xdd1dddd4ddddddd0dddddddddddddddd7dd
theorem inkColumns (i : Fin 35) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<35)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<35)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 35 at i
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
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨28,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨29,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨30,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨31,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨32,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨33,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨34,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 35 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582859661292048,#[1, 0, 2, 3, 5, 4, 9, 10, 11, 6, 7, 8, 12, 13, 15, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 23, 24, 25, 32, 33, 34, 29, 30, 31]⟩,
⟨3582863685857808,#[1, 3, 5, 0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 14, 17, 18, 19, 26, 27, 28, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34]⟩,
⟨3582859676037648,#[0, 3, 4, 1, 2, 5, 9, 10, 11, 6, 7, 8, 12, 13, 14, 16, 15, 17, 18, 19, 23, 24, 25, 20, 21, 22, 26, 27, 28, 32, 33, 34, 29, 30, 31]⟩,
⟨3582863687823888,#[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 23, 24, 25, 29, 30, 31, 32, 33, 34]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 35 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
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
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1036) (decoded [7, 385, 1538, 3073, 6146])) (decoded [52, 56, 84, 88, 100, 104, 112, 644, 772, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [52, 56, 84, 88, 100, 104, 112, 644, 772, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 1036) (decoded [7, 385, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact03P1036
