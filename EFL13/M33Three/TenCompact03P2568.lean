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
namespace EFL13M33Three.TenCompact03P2568
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 1538, 2568, 3073, 6146]
def xs : Array Nat := #[28, 44, 76, 52, 84, 100, 644, 1156, 2180, 4228, 772, 1284, 2308, 4356, 4612, 5124, 56, 88, 104, 5128, 112, 4624, 5136, 4640, 5152, 4672, 5184, 4736, 5248, 4864, 5376]
tenPlans 0x540260148094051024814209105042420070a0401a00b0038a0248122089042820c121088842420a100c805401a013005801c 0x300540090044021010408104042011004800b00541090044021010408104021808a0048022010808204082020c0050024011008404082010c0850024011008404102040c0050024011008404101800a00480220108082030014009004402100c00500240110060028012007 0x1a7306cb58293ca856bb21370c59c18a64ba180769658370274c54b29a1937a460 0x494d6dddddddbdd8dd75ddd1cddddd9 0x1a7402c93587265980b95c30284380b164ba180c747a1366b71c54923ac753ab60 0xdddddddb6d6ddd4d6dcdcd3d8dddd9d 0x1a7402c9b859376485bb21370859ca1862b8061c553a9476b79c14529ac137a460 0x44dd3dcdddbddddd737cd8d44dd27dd 0x1a7342c0b8673ca489b29c3b6854185a9cba180679726386b71c54923ac753a410 0x9d4dddd50dddddd59d6544d5dd14ddc 0x149356c0a8273c4986bb213a985ac85214850176426a0374b17ca7b293c4359560 0xd9d966cd0dd44dddddb66dddcdddddc 0xa18625349725731b6a36c718b59a60278053124a947182a083b497286ab450631 0xdbcbdcdcdcc4ccc9ccc6c685dcccccc 0x19436c70a8b750398aba213c6859c831724a187c62590a76b1405490bac2533469 0x2dd6dddd00ddddd5ddc5d6b1d6d21dd 0x1a6054c9b8293ca786b241360859c85714b21876a6320970b1ac5492b7a351c460 0xdddd3dcdd7db9da7ddd5d84ddad4ddc 0x107346b9a8c43ca985b921376854c561a2ba180672305960b74c14925ac7a31460 0x2dd7d5bddddaddc58365d8ddcdd2ddc 0x1a7946c0b83c93a465b521376894c8b162b0185c62570389b7ac54302ac2a91467 0x274ddddd0ddbdd3ddddd44d93dd41dd 0x192546c0a8375ca486b62130a853c8b179ba687499350677b12c54912ac9323460 0xdd42ddcbdd7bdbdd7dc448adcdddddc 0x1a4502b978c406897539217cb851ca8362b3084c743a592601bc84925ac167ab60 0xa50dddddd3d31ddd6dcddddd6dd2ddd 0x1a702b6938c9a36485bb21376055c89164b6187c994a837a752c12b053c430946a 0x45d2ddddddddddc87dccddd5307dddd 0x1473560bc82a3c6985bb01369879ca5164b8125a747a038b015c74a2937c389460 0x495ddadd9ddcbdd48a4d6dd1d2dc1dd 0x19740653b8a735a98642613c085ac865b9b2180c74375690b7ac59a2b4c1a29460 0x44dcddc7dddb7ddd7ccdd8dddd1d7d1 0x1073b695a827259436b9643ca854c851ab19280c728073607b1c5416bac2399460 0xd44cd6c7dd7ddbdd7cbd4dd4ad74ddd 0x1b9346c0a82736a982b201396855c8ba71b4187ca0352677b1ac54025ac1399460 0xd949d6cddd7bdbd573ccd8dd62d4ddd 0x1b739c05a82736ab9c42413a9859c8b6a4ba185c74370686271054c25810a3b469 0x4dddcd07b6dd7ddd73dcd6d6dddd7db 0x1b7640c9a82759a482b24139a853c8b049b1087ca23506767bac542751c1639460 0x63dd0dcdbddddbd5ddc538d6dadd921 0x1a4956c7382952648cb2c1376b53c8ba71b01576a2308479b1ac54025a21389460 0xd9add6dbdd9bddd8d8dc6dd4cddddd9 0x1b6357c9082935a486b241307a59c85a41b0187c6930867621ac5427bab1539460 0x4dddb7cddadadbd8432cdd264d2dd9d 0x1a7346b058943a856cbb213c6895c98142b4187c62390670a17c84925ab523a460 0x2dacd6c707d5dbddd3d9ddd1677d1dd 0x14b602c9a73c059687b2a13768576895c4b91832042a5370b7ac54b65ac1329468 0x4d0dd8dd9508ddd5dd4dc03dc014ddd 0x14b30659a8270ca436b2b93c065ac861791928567785b360b1ac54719ac2a39840 0x4d4cddc5ddbadd747dcd4ddd4d24ddc 0x6a75b03928c45ca928bb203c6859148c62386174a6954c77b12c54b05a3a209061 0xddd1a413977d1ddd74bdd8ddd7addd3 0xa1945263871c8326b9352b097c7945068061243a17a856a8079339b841475ab62 0xdb4bbddd6dcdddd81ddcdddcdddd0d1 0x14b37509a8273ca986b20639b85ac86109b412567125938c0726a4b753ca38146c 0xdd6cd5d6dddab7d4d8dddddd0dd42dd 0x41973652a82c364189318a7b965920687078a62c53214ab180969a52407433b51 0x4bcbcdcd5dcddddcbbbdbbbcbbccddd 0x14b9062578373ca986b92bac0854c8517213785a643296717b2c5b04a9c9341460 0xdbdc66cddadd0ddddacda8d66dddddc 0x647952c0a81c23a984b120b97856c8a549ba185c04321676370c5b0257c19a9463 0x47ddbd4ddd6addbd7d7d48a6dd1d7dd 0x1b4906c5a824256987ba213768c1c8b079ba6803743a75801b2c54915ac9234316 0x940d3d7d55dddbdd73dcd0d550ddddd 0x1a734609b8270ca963b2013c695ac8b591b1985670378262b74c541758c1a0a463 0xdd44a6cdd52bddd5ddc06dd59dddaac 0x14b05ac9632723ac86b921360856c85a74b4185c79370622b7165490bac253a418 0xdd4da8cdddd87bd47d9cdd4dd014d9d 0x19a30475b8c73c4982b2013c6856c8b179b218547a372686b71c54025aca939410 0x969d449d65db0d0dd3c446d5cdddd9c 0x146972c5a8b725a486b9213b085ac0147541083c79320686b7ac87925ac3a11460 0xd6dd30cd0ddadd9489ccddb5ddddd9d 0x5a340279b6c72ca9b84b214c63994a8071b8570367358c96b10c54921ac123a468 0xad0dddd8addddddddd3dd6ddc0bddda 0x1a734650b8943ca786b923c07515c8b142b9180670728563b12a549c2ac953a460 0xaddc66ddad4bddd873d64d53d3dddda 0x1c530649b8293c4786b20135784ac86174b42856923a6971b0ac509ca7c25314a0 0xdad56ddd79bb9ddd53d6785d9dddddd 0x574906c3b824139086ba21360856c8b279ba180c742a6385b92c14703ac197a436 0x94107dcdd35b7ddd49c5dd953dd49dd 0x1a534679b8c73964a5b2013c6854c8b1a9ba185c728a0390b79c549253c73214a0 0xd45ddd79d0bddddddcd44d5ddd41dd 0x13540679b8247ca083b201ac6853c86a40b9185674329765b32c1409bac107a463 0xddd5adcd9a5bddddddc0d0d7c2ddd01 0x147906c5a237356984b921306854c85162ba180c749a5322b70c13b46ac7099468 0xddd7d8c7dd287dddddcc6dd1ddd7ddd 0x107b5629a84b53a98676413c7859c8ab428a106c5432b697502c1490b6c183347a 0xd70c3d2d9d5adddddbcd9d7dddddd91 0x1a705623b8495c3a86b2613c7854c8b963b9183a5062a784572c10937a14bcc460 0x7dcddcda95bdd0ddddda971ddddd91 0x1ab04967582723948ab9213c0846c85174b5187ca235a68760ac14902ac2b31465 0xdddc3bcbddd5bd9ddcc4dd667dddd9d 0x197042c5a83c23a4596a21376854c861b9b6185c7932075ab71c54b298ca379460 0x9d4dddd6650dddddbd3d486dddd41dd 0x1a435829bc743ca567bb2137685ac6817989150474b09360b72ca4a93cc8a36410 0xddd5d6d26ddddddcddbdadd17d2ddad 0x1a634570b8943ca985b9213c685528b17cb4180a70395c6ab72c149652c3271460 0x26d2d67d0daaadddddddacdd76d4d9d 0x10b456c9a78425a983ba2136c853c85769ba180c64309870b12c5a79b2642135c0 0x23dd3ddd9ddd7bd7d7cddda16dd41dd 0x17b502c9a83c37a486b82130a659c15764ba180c68325476b70c5492bac3011489 0x4dddd27d9dd67bd76d7dd4a46ddd7dd 0x1a7345c0b82725a486b96130285ac85164b9481c72795386b01ca3a2b974ac9460 0x634dd7cddddbd73a7ddcad3d31ddda7 0x1a795620b8475c6983b9213c485bc84a628a160754329a70b72c5569bac1894a10 0xdddd6dc707db77ddd3cdddadcd1dddc 0x1b730569a8270ca98632a139c859c8b1648420176235b470a6bc14c15a72839450 0xbd0cd567bdddd77dddc5d4446daddcd 0x1a926075b34934a586b2613c784ac8b165b9180c74329756b72c14509aca301468 0xdddc08c759d8dddd93c5dd7d72add5a 0x1b765039a82425ac86b9213c7854c8b5619a01bc74620389b12654712aca389460 0x64bc07cdddda7ddd78dd4d3dddd4d7d 0x1b7206395847354986b29130a856c8b1a5b4180c7275a365b70c1496acc2301469 0xdddc6ddda7dbd7dd7ccca8ddddd47dd 0x1a7506c9b3493c7486bb21360854c85261ba1879623a9457b10c54029ac137a468 0x2dddd8cdd9b8dddd73cd9d7467ddddc 0x14790bc5382ba45986392c3a08638152c4106c5ba43ab26786ac5419b0713904c7 0xd7d7dbad5dddddd6d84dbd5dddd4d9d 0x107346c9b8243c598abb21c7685a682541b4180972309780b73a54569ac137a460 0x3aaddddc99bdddd5ddc59d7dcd1ddd1 0x97b526c1048c38a146ba21365496c892540913ac743b96570b2c5850baca471863 0xdb7d3dddd1d07dd7d48ddd7872a8ddd 0x107346c9a82735a4829241c63856c8ba49b9180c7205936301ab54529a76c1b460 0xddd7d7db9ddad7757dddd8d1d7dd12b 0x1a75064938cbac948679217c045bc86132491876a23a8b60b1ac55b27ac4379560 0x2bd76dd4ddd30dd8ddc63b75cdd219c 0x107345c9ab2406a957c521376891c83a69b0a87592805376b14c749021c1352468 0xddd4d8cd6dbadddb6dcddda96ddddd2 0x7436c158b20ca3562b421706953489b671b8957ca23a169a73bc548017c1039468 0xdd4c49d59d4bddcad2ddcd5ddaddd0d 0x3796c1a82b0ca486509814ab952c046572b92735023a1678b73c549017c123846a 0x6d49d1ddd5d5dbcdb54dcc96d0d4d0c 0x7a36c1592b0ca9862b527046518c18b674b2380a537a94697b0c548c0ac1323469 0xdddda8d599ddd7d8d6ddd44ddd01ddd 0xa1952436871b6438793c75689479452680ab4235b263a8098716a719310b55a42 0xd1d12ddcddddcdddddddddadacdddd0 0x10b347c9a85435a986b921cba836c85172b4107ca093567621ab340237b58c9460 0xd6d47dddddddd2dddddddddddad4ddd 0x149356c0a8273c4986bb213a985ac85214850176426a0374b17ca7b293c4359560 0xddddd6dd0ddd1dddddddddbdcddddd4 0x3a195840267158492600236b894764329805a43b1289c1701a7b371596b3a58642 0xcd5bdcbcccdd0d7cd6bcbdadadcdadd 0x19436c70a8b750398aba213c6859c831724a187c62590a76b1405490bac2533469 0xddddddddd0dddbd5ddc5ddddd6d2dd2 0x3a1896204571c759824042b983767435980253ba984ba36a70153170b696a48152 0xdddd6dd2ddcddddddddcaddcdcdddd6 0x107346b9a8c43ca985b921376854c561a2ba180672305960b74c14925ac7a31460 0x2dddddbbdddddbcdddd5d8ddddd2ddd 0x1a8456b90c272c9486b9263c0813c56174b91876a23a1477ba0c149a20c2535468 0x4ddd3ddbdd7ddddddddddd94ddddd5d 0x1a3456c9b87c23a587b97135682ac8b174b9180c64609370b7ac24392ac5a36410 0xddddd6dddddd7dd2dddddddddddddd5 0x1473560bc82a3c6985bb01369879ca5164b8125a747a038b015c74a2937c389460 0xddddddd09dddbddddaddddd1ddd4ddd 0x915340c7b8273ca165b2983b6a46c8a174b4180577095362b9ac547938c2a36410 0xddddddd56dddddddddddddddcddddd2 0x1a435609b8273c4985b9210b6845c86271b4187a623a9677b13c54c259013c5460 0xddddadd0dd7dddddddddddddcdddddd 0x41892653a72c76351b3571a9b695042780b2a14ca1b284974586870b303649a51 0xddddddddddddddddadd6dd8ddddcddd 0x1073b695a827259436b9643ca854c851ab19280c728073607b1c5416bac2399460 0xddddddc7dddddbddddddadd5ddd4ddd 0x1b9346c0a82736a982b201396855c8ba71b4187ca0352677b1ac54025ac1399460 0xd5ddddcdd0dadbd5dddcdddd6dd4ddd 0x1a7346b05827bca46324013c625658219cb91574a238067071bc54a758ca293960 0xddddadddd0ddad48d8dddddd9dbd1dc 0x14b602c9a73c059687b2a13768576895c4b91832042a5370b7ac54b65ac1329468 0xddddddddd5ddddddddddcdddd0dddd1 0x14b30659a8270ca436b2b93c065ac861791928567785b360b1ac54719ac2a39840 0xddddddd5dddddd74dddddddd3dddddd 0x17854cb9a3295ca427b6013a28523a9174b87a3492859c76b79054c13006c32418 0xdd40dddbdddd6bddddd4d0adc1dddd0 0x14b37509a8273ca986b20639b85ac86109b412567125938c0726a4b753ca38146c 0xdddcd5ddddddb0dddddddd4dddd7ddd 0x154306c7a89734a286bb2136084ac89172b9185c64352670b7ac54b25ac9231460 0xddddddddddda0ddddddddddd6ddddd9 0x8a7906c5312415a9603b21306893485269ba187c6239587b104c5497a8cb3aa460 0xdddddddc5dddbdddddd2dddd67d7ddd 0x1a90465378c90ca486b2b13c7853c86a7427195460389672b1ac5049bac2513a60 0xd4d69d5dddddb4dd8c4ddb6c9dd1dd 0x1b69073ca8273ca986b9213ca854cab278b07856a4956376bc2854105a7103920c 0xdddddddddddddbddddd6ddadddd4ddd 0x1c730649a8273ca486bb2109a85ac82514b918567367925721ca50b3cac4310469 0xddddddddd9ddddb5dddddd2dddddddd 0x1b6542c9a807369c85b921306854cab172b7180c36305a75b90814762ac2a31b64 0xdd4ddddddddd9d7d7dddddaddddd9d2 0x63754b201897318945b201ac6859c15b64b3647ca2095a77c0485893baa1322460 0xddddddcddddddcddddddddadddd1ddd 0xb9684517a03a753c69886147b530ab3549b9431a27968258a360102ba541c896c7 0xdddd2dd1dddddd0ddddddcddddddddd 0x54a80c29637a97428b671c9328bc63b8503590a26b7a281617a08540ac37c6cb59 0xddddddd24d1ddddddddbdddd5dddd0d
theorem inkColumns (i : Fin 31) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<31)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<31)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 31 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 31 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582859676037648,#[1, 0, 2, 3, 5, 4, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 16, 18, 17, 19, 20, 23, 24, 21, 22, 25, 26, 29, 30, 27, 28]⟩,
⟨3582863671112208,#[1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 16, 17, 19, 20, 23, 24, 25, 26, 21, 22, 27, 28, 29, 30]⟩,
⟨3582859661292048,#[0, 2, 1, 4, 3, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 17, 16, 18, 19, 20, 21, 22, 25, 26, 23, 24, 29, 30, 27, 28]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 17, 19, 20, 23, 24, 21, 22, 25, 26, 27, 28, 29, 30]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 31 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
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
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 2568) (decoded [7, 385, 1538, 3073, 6146])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 4228, 4356, 4612, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 4228, 4356, 4612, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 2568) (decoded [7, 385, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact03P2568
