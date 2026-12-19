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
namespace EFL13M33Three.TenCompact02P648
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 648, 770, 3073, 6146]
def xs : Array Nat := #[1168, 4624, 1184, 4640, 1216, 4672, 2192, 2576, 2208, 2592, 2240, 2624, 4240, 1552, 4256, 1568, 4288, 1600, 1296, 4368, 1312, 4384, 1344, 4416, 28, 44, 76, 52, 84, 100, 56, 88, 104, 2320, 2336, 2368, 5136, 5152, 5184, 1156, 4612, 2180, 2564, 4228, 1540, 1284, 4356, 1288, 4360, 5248, 5632, 2308, 5124, 2312, 5128, 112, 5376]
tenPlans 0x1500038502121140448258029011082844410a08604842281110920424251028414104a0248122006802c00e00c805401a013005801c8a015022405208881440c810c03104280c2109052023014408a050822424804c09101282420490 0x300540090044021010408104042011004800b00540090044021010408104042010c0050024011008404102041010804302144090044021010208043021400900440210104060028012008404101800a00480220108082030014009004402100c00500240110060028012007 0x12730a6954c90c643728a413cb0586921c3b8190b7b52c70879c548b271653a460 0x2ddc2d7d5dd55d8dd1d6bdaadddd6dda1addddddaadaddbd5dadddddd 0x9a7056c418273ca4852bb41306892a68192c815736230c77ba0c92946ac1837405 0xdbd2a6b53dd9dd3adc3ca1dddaddddaddddb5ddd503d4441dd0dddd4d 0x1a34b6c908240ca9862b92137085ba6817cb81953745c37ab70c54b6201283a4c9 0xdad35bdd0d4dcdd3d16cadd5dddd24dd162dd50ddd5ddddd57add3d7c 0x1a7409c358270354896b421390b58a38162b905b16b2a46627ac5403bac1589240 0xddaddcdddd865d2d7ddcdd8d77dd17adcddcdbddb9d6dddd29a917d6d 0x173640b5a8240ca9825b9213c685b5c8142b814937250376b74c53092a1c876490 0xdda3db7da2daadd3d10cdddd7dddaddd10abd9aadddadd97ddaddddd0 0x1a709bc538230ca9862b461297058a58192b415b97032676a74c54b02ac130a469 0x6dd2dc4d3d8dd6dbddbcdd8d7ddddddd1d2dddbdbdddddddd6ddd7ddd 0x597cb061a82406c9872bc2137a85ba58942b8140b742937b27ac55103a6c8394c6 0x9bddddddddd5d313d136d9ddd6dddcd0dd34dd0d0cddbdddcdddddd4a 0x1b5406c9a3873ca9862448139065a9c81a2b2ab706435972b71c54576a1c23b490 0xddd0dddbdd352dda2ddcddbddddddddddd3dd78d0d00d0d0dd5dddddd 0x5a4302c198793ca4872b7410365c26b81a508190a7925376b3ac5470bac2936814 0xbdd28bddd5ddddddd1dd61d07dddddd0d2ddddd8ddddddd1ddd2dddd6 0x3a7906c518470ca9862b241b90856a5819cb816b07432670a73c54b25ac183a460 0xdddddd2ddd95cd4bddbcd1dd77d2d4ddd2ddd5d2ddcd2d41d6d6b737d 0x105346c9a8240cba862392137c85bac8172b81b56703a972b74954905a0183b41c 0x2add7ddd67d6dd9d667dcd5dddddddddddbd92d66ddddddd666dd67a 0x1a490635bc240ca9782b7213c06583c8192b8167044b6722b7ac54905a13ac8439 0xa2bddb7dbdd5576dd1dddd6dddd0ddd81dddd52d0d39d09ddd683db5d 0x1a7956b0c8490c74a82b42031685ba18c92b815706243c90a79c529367b15ca460 0x2dc3db7a3ddd4ddb2c3dd45ddbdddd73dd3bdd732db43dddad3dddddd 0x1a7309c6b8490ca4852b42130c85ba58193b867b04237c9ba70c54962a32811467 0x2dadad7dddd5dd3bdddd6675daddad19d9657ddd2ddd0d4d3d7d1ddd7 0x5479063bac270ca986239213c0b58a38516b817504469272a7bc5410bac8239461 0xddadd441dbdd6dda7d6dd1d6d7d0ad798633dbdd09ddb04dd1d8dd67d 0x3b704a5918640ca1852b9217c685a6541a2b83b7a42306768b9054079ac123347c 0x2ddddddb1d05dd062ddcbcd56bddddd0dd3529dd2dddddd8dddddd3d0 0x167349c0a829bca486354213ba8706c8a920b10854532676b20ca491257c51b463 0xdddddd5da5d7d85adddbd70dd77dddd9d9ddd3a35ddddddd8d2757ddd 0x1a73460258c70ca9862b4213c0b589681a2b81b7060293b5b7ac24973a8153c410 0xa4bd94dd5dd644d3dd6dd4dcddddd4a9cddbddd44cdd9dddddddddcd9 0x173602c5a8940c59862b9213508cbab8174c81b93743a276b0ac74702ac1329465 0x6da3d7dddd6ddddd3cddddddddd6ddd91ddb550d49cddd9d37a2dddda 0x1a79b6c4382704a968234b13268c5658192b815ac7032674b7ac57b09a053c1a64 0x9dd2d3ad3d9bdb3ddddddd5d4dddbddb1d352dd30dd94ddddddd0ddd1 0x3c7b0641a8271c54806b4613b8259ac8052b81270323a67ac7059917c6b4239451 0xddad5cd0d0d5dd2bddddd42ddbdacddddbd4dd6dd04ddd2d5da6ddb5a 0x9a1b40c8362c03a1462b42137958b6c8352b8a94175b2376b74c91802a0ca39465 0xdd5d67ddb57dd6da1107dd5dd7ddd1ddd02cdddd57ddd85dd56dddd5d 0x5b7346c081290c648a23241306a586b819a481b507a32c79b70c5452a7c813946b 0xdda2d7dddad7d4d6acdcd1bad7d2d4ddddddddd2addd0dd16ddddc09d 0x1379b6c0a8270ca9862b241ab9c50a581c4b835702402c771b0c54932a8a536419 0x4ddd8bd3dddddd4d716dd3567bd71dd6d6d5bdd24dd9b99ddddddddd9 0x10694ac5382903628c4b42137685bc58172b815067c2a376b74954b03a9183a216 0xddd4d7dddd7ddddbdd0cdd5ddd90dddd9ad9dd23ddddd0ddd7aacdd7a 0x1b754a3608270cb489239401c2853638451b83901721a676b70c575b2ac483a469 0xbdb2dc9dddddddd6d5ac6ddddbd0dddbcad9dd29ddd2ddd0d5aadd0da 0x176340c8a9240ca9762b961a02bc8a51872b845907230676b73c549a21c1538460 0x3bb25bdddbddd4dbdddddd5dddddd48d1ddb5d2dddbddd983daddd3dd 0x7056c1283b4ca2843619132685a4b907c268180b5a3a975ba90c547569c1378462 0xdda5dddddda34bddb7dd040bbddd01ddcdddddd7d1ad9443dd6d2ddd9 0x74a6c138290c31845a0213b985672972c6b42870ba0a9656ba5c34901bc1373418 0x4ddb4da4bddadcb6bddd545dddddd45dcddddd5d1835dd45d69d0da8d 0x763ac1582b0ca6892b3410423587a90bc268187cb33a9566a70c54981b6137c4a2 0xd4d594d42bad7b45d7dddd2dddd00dd914250d0bddd59ddd2db425dd9 0x7439c1a82b0c96841b3513a27586ba5b02c81857b43b0726a70c549382c163a469 0x9dd0624420dd6dd8d6dd5ddd9d9ddd0d1925d9ddd7cdd940d20d9ddd0 0x7936c1582b0ca08916321346058ab50482cb287ab43b956ab70c549326c1036418 0x9d2ba494dd4d7dd5daddd91da7cddd79d1dd7ad61dc7d9ddb6d4dddd7 0x7496c135280ca189b632102689ba3c0752b8487a533675bcba4254901ac1037469 0xddb1a24d2b6ddcd5badd59bddddcdddd1d0d7a9615dddd95d68dd32d9 0x7936c1582b0ca1890b3214b635872564c298287a033a940207cb54986bc137541a 0x9dadddddd0bd74d4b7add91bdddd01ddddddd6ad115ddad0dbd4ddad5 0x7459c1382a0ca684201513029587b049c2b8187cb43a9656b70c54581ba1639362 0xdddba56dbda37cbdb7dddd2dd7d0dd0ddd2ddd5dddddda3d2d9d230dd 0x79a6c13824043c896b521206853cb96472b81850b33a952270ac54901bc1a38476 0xddda9dadba47c4ddb7dd5dc0ddcd7da91dd5d6ddb7c5ddddadbdddadd 0x5970b431a8270ca9862b4213c806b93815ab8a5b63542c72071c67b96ac4395410 0xd0ad63d96dd26cdd76dcddddbdd2d779d4a051ddbcd5dd91466d5dddd 0x1a7346b908270ca9824b24130685ba98c54b8057b6530c71b72c44279ac1833560 0xddad56ddddd9dcdbdcad99521addadadadd5d9d35cb6dd563526dcd56 0x1678a3204590395c7624972a843150c215a41462538b3945907b6a903c18c76ab2 0xbdddcb6687cbbdadbdddbcdbd1dddd7d8daddbbdd8bb0d8d766dddbbd 0x137b0659a82b0c573624421c7a856ab9612c4180733c2672b0a85490b1c7531469 0xd43ddc30ddb558dd8dcd9d86dddabdddc6d5d909ddcd99d3a88dd5dda 0x107349b5a82b0c9478234213c6859ab8296c81970423ac7607bc545a81c1239460 0xd0addd703dd25c3d65dc6ddddddabd7d1ddbd563dddd5dd0ddadddd56 0x1a790cb853203c59872b4213c685b6ca192b4150b727a636b78054302a1c53a469 0x94dddd7d983746d6d1dd6d8dddddd4d01d39d824ddb98a988daddd78d 0x197806c5a3273ca5892b06132bc58a58162b9b5037238677c0491490ba1a23846c 0x47a29d44ddddddd6d1ddbdd07dddadd91bdd2dddddcdddadd6dddcd7b 0x197063cba8570c89652b42160a85b658193c45871aa70c9b174c243259c6389460 0x9dddda4d0ddd3d3b713cd9ddbddd127dd0dddb2d3ddab0aaddddddd2d 0x17489ba3256092a567b46a23145980c27a3819456783067017a4c28b59986b03a2 0xcddbccddddccd5345dbccdccd1dd1cdddb3cc3c6b1dd055d3ddbdddd4 0x1935b6c0a8250ca9862bc213680aba52174b814b36034c9a587c49b257c1239460 0x9a73dd97705d4d4d3dddd94dbddd5d7d1dd440ddb6d849d03746dd674 0x5b791634a8243c798a2b20a3c6859a5840cb81b736269307b04c55902ac2837461 0xdb2d67bdd95dddbcadcd1dddb1dddd9dd1dd47dd1d649d160d6adcdd 0x107956cba8240ca985232bc376859ab8194c81203743297b702c54905ac183641b 0xddadd7d03dd55d3d4c3ddd65d7ddadd6c61ddd634136dda665a6dddd6 0x1a34b6c908240ca9862b92137085ba6817cb81953745c37ab70c54b6201283a4c9 0xdad357dd0d7dcdddd167add6dddd24dd162dd50ddd5d9d9d57ddd3d70 0x1a34b6c908240ca9862b92137085ba6817cb81953745c37ab70c54b6201283a4c9 0xdadddddd0d7d5dddd16cddd5dddd24ddd62ddddddddd9d9dd7ddd3d70 0x5b3746c9a2170ca9862b4a136205869817ab81503903567ab74c24b729813cc460 0xba03dddbdd2952dbdddc91dddddddddd8dddd02d0dc2ddd03da8dcdd2 0x1a794c05b8290ca4872bc2137685ba38192b8140579b2c72b7a56c963aa18346c0 0xddd5d3ddbd3d5dddd5306dddddddddd91d3d4d6ddd0644d55ddd0dd56 0x1079b6c5a8260ca9542bc41372b58638192b81ba07260c70b74c58432ac1376519 0x9da207dd9dd55d0ad53ddd5ddd80dddd6d39d52addd95895544ddd95d 0x107b4639a82b0c79862a921ac7856ab8152481503726a30b374c54907acb811469 0xdd035dd4d3dddcddc50cd956ddd0ddd0c6d5292ddcdd909dd6d6d3c5d 0x1073b654a8270ca4862ba423c9658938152b812057967457ab0c5b930a8123c416 0xdd05dbdba6ddaddadddc9dd67dddad09c61d4ddd91ddc49dd5d62dc4d 0x1a754930b8295c7682ab0412c685ba6c184b8169033bac00b7a854972ac1372416 0xd4d0d37dbdd30c4dd5d36dd2dd50ddd9dd26d5d29ddddd35d52923ddd 0x1a754930b8295c7682ab0412c685ba6c184b8169033bac00b7a854972ac1372416 0xd4d0d37dbdd30c4dd5dc6dd2dd50ddd9dd26ddd24ddddd35d22933ddd 0x1a7042b53c9b0c5984234213c60786b819538b975a03a6761a4c50725ac8321460 0xdddddaad35dd56ddcddd5dd77dd4dddd8d3d9ddd2c49dd9ddda2ddcdd 0x1a73b6c908290ca4852bc0137685b6581a2b8152b7230c90b7ac54962ac1374a60 0xabdd5d443d3d2d3dddddd4dd9dddddd91dd5d9236dbdd44d3ddd2d796 0x1a75b4c908240ca9836b921c0685ba38152b8197b4240676b7350a57232c81a4c9 0x3bd6dd7d0dddd60dd1ad6dd3ddddddaddddd0d6cddc69d2dd5d4ccddd 0x197046b5a8370ca9865b4213cb8a693c182b8463b7b90672710a54735ac129946c 0x2dd5dddd02d5a42d25dc54d32dd0d40dddd0d5dddddd5dd0d6dcddc50 0x197046b5a8370ca9865b4213cb8a693c182b8463b7b90672710a54735ac129946c 0xdd5dddd02d5442dd5dc54d32dd0d40dddd0dddddddd5dd0d6a6ddc50 0x1379460ca8290c638a5b4210c685b6b8192581b734932c72b7ac44975a01836410 0xddac5d7dd2dddd2ddddddddd2dddddd9d50bd57d5c0d53dd6a2d0ddcd 0x9a7046c1b3270ca4862b92130c85653a182b8167a42b9c75b78c94973a0a231460 0xd5bc5dd4bd349dddd5ddd1dd50ddddd9d03d2ddd6ddc54d1d656dc08d 0x167352c0a89705c8962a4c130285a6b9152c41890b06a37ab74c54572bc1389460 0xddd26a4d3dbbd8a38d6dddddd7ddd7ddd2d3dd23ddddd8839dddddd72 0x1a74b0c853240ca652b99b1306758a3c152b819706470c58ba79546b23c13a8410 0xddddad9d523dddd9dcdc6d57adddd4addd29dddcddd6966d7d2d2dd86 0x173506b9ac290c34862b4a13c0b58698172b80923725a677b1ac54032ac1538460 0xdd7dd74d5b4d5cdbc66dd4dd7dddd4dd8ddbdd2ddcbddd4d57a82dcdd 0x10439c5ab8240ca9852b9213c685b65817ab817904420376b72a54309ac123941c 0xdbdd7dddbad5a6d3dd0d6d756dd0dd7dddd57ad3ccd7d0ddd7dcddc76 0x173640b5a8240ca9825b9213c685b5c8142b814937250376b74c53092a1c876490 0xdda3db7da2daaddbd107dddd7bddadddd0dbd9daddb6dd97ddaddddd0 0x1970b6c5a8270c94862bb2136085a658192c8157b423a670b7ac54972ac1833460 0x9bdddd4dad44dddddc3cdd5d0dddddd91d3ddd2ddb3dd44d3daddddd0 0x1a7046cb283705a4938b421936058c68192b81a736320c7025abc4b756c1a59410 0xddad56addddd542bd59cb49dddd7d4a7dd9ddbddd3ddbddd23d79dd9d 0x1b740632a8970c6985244913c6058a51693b82b73649a270b7ac54175a813c9460 0xd0a35ddbd0d5dc3b82dc2db5d8ddbddddd2ddddddc3d0dd8d0ad3dc2a 0x19ab07c568230ca97826741206a5b583914b918032452376b0ac531b2ac7a49470 0x4ddd8cdd3addc34641dc9d7ddbddddd197dd4d624dc6dd4d5dd3dcdd6 0x137056c9b4270ca9862b421c6085b9381a2b81b567492672ba3054705ac183941c 0xad8daddd0dad5ddadddd9d357d73ddaddddddddcd6cddd4dd6d6cc970 0x3a7906c518470ca9862b241b90856a5819cb816b07432670a73c54b25ac183a460 0xddd2dd2d9394cd4bddbcd1dd77d2d43dd2ddd5d2ddcd2d91d6d6b737d 0x1a490635bc240ca9782b7213c06583c8192b8167044b6722b7ac54905a13ac8439 0xd2b5ddddddddddddd1dddd6dddd0ddadddddd5dddd3d5d9dddddddddd 0x5479063bac270ca986239213c0b58a38516b817504469272a7bc5410bac8239461 0xdddddd4ddbdd6cdd756dd1d6d7d0add98133dbdddcddb04dd1ddddc1d 0x1b9046c5a83905a4862b42130785ac581a2b81b936230975b0c974972ac3821460 0x2db3dddbadd644da2d6c74dddbddd4d7dddddd7326c7ddad3666dd6d1 0x3acb6215089705498c2b4213c9b58958372681a0c7c0a375b60a4476b28123941c 0xdd0dada6dd4d4dadddddd1a676ddd4d9dd3ddd0d2ddd6d9dddadd1079 0x3acb6215089705498c2b4213c9b58958372681a0c7c0a375b60a4476b28123941c 0xddadadaddd7d4dbddddddda676ddd4dddd3ddd0d2dddddddddadd10d9 0x1b745ca968340ca9872b62139c0589481a2b8173b6230766ba407450b28125971c 0xd60cdd7bd0da5d3d27dad5c35dddddadddda7dd35ddc059d3ddcdd9dc 0x9a4306c1b8270ca4862b92136085b538172b8149062b5479b70ca35720ca841463 0xadad5dadbddd9ddddcdcd1dd5dd9daddaddd4d2d66cd5dd1d656dc67d 0x1470c569382bac5687232a13768096b810c4895b1443a67a27bc0402bcc183946a 0xadd2d3dc3adddd3d705dd9d7addd1d795d3d7bd3ddd5ad4990551dd9d 0x5a9876321416794825348207ab961c2508903264a6457a1b958a9a0b3847c6372 0x51b5cddddbccd133bdcc3ccd1ddcbdd0dc3dcdddd7dd3dddddd7ddd3d 0x167349c0a829bca486354213ba8706c8a920b10854532676b20ca491257c51b463 0xdddddd5d55d7d82adddbd70ddd7ddd0dd9ddd3a35ddd0ddd8d2757ddd 0x1970b6c5a8270c49862b4213a085ba58192b84971623ac70b7ac12b465c1839460 0xddd3dbd90d35dd3d3c6cdddd0dddd47dd43dd5d36d34dd9d36a6dcdd0 0x17c80b59a4240ba986239213ca85b65a172bc1953743b676278c54b02a0138c469 0xddddddd0ad4dd63a4637ddd570d0dddb1d0ddda3dd3d90988ddddddcd 0x197456c0a8273049825b4213a685b9085acbc1b736239a70b74c541269c1839460 0xddddddddd28dd83a7d3c0d8d7bdddddddddbaddddd365ddd82ddd7dd6 0x5a4806cb19270c39862b9213b50c8ab8172c41395752a89a074cb49675c138a460 0xd0dddddd807ddddd3c6dd1ddddddddddd62dbb236dc5ddd1d6a6ddd7d 0x1940b675a8270c69842b2413c0856a98376b81693704a37ab72c5250b1c1834069 0xdda2dddb3bd5dcddcd3ddddddbdadd4d1dddd5dddcdd5dd3dd64d3cda 0x1b5906c7a8240ca9862b912308c5a638142b80a2b7469172b7ac5593b71c030869 0xddd5d7db4d47dddbd53d7ddddd5dadd4dd14dddd4dcdddddddaddc64d 0x9a1b40c8362c03a1462b42137958b6c8352b8a94175b2376b74c91802a0ca39465 0xdd5d6dadb5ddd6dddd0ddd5dd7ddd1ddd025dddd07d9d8ddd56dddd59 0x5b7346c081290c648a23241306a586b819a481b507a32c79b70c5452a7c813946b 0xddadd77d3add543dd5dcddbad7d2d4ddddddddd2addd0dd16ddddc09d 0x1379b6c0a8270ca9862b241ab9c50a581c4b835702402c771b0c54932a8a536419 0x4d3d5b33dddddd4d416dd3567bd71dd3d6d56dd246d9b94dd666dd6d9 0x1379b6c0a8270ca9862b241ab9c50a581c4b835702402c771b0c54932a8a536419 0x4d3ddd3ddddddd4d4d6dddd6dbd7ddddd6ddbdd26dddddddd666dddd9 0x197a5c04382740a9862b2463c085b6081acbc152b3438276b70a57942ac153a469 0x9bddd396b88d5dcb76dd998ddd96d77d1d1dddd2d1bad99d3dddddddd 0x1a74b6c508290ca58624401372856a58192b8167b3930672b7ac44ab95c1839460 0xdddbd3dbdb35cdd47c3ca5d7ddadad7ddd0d05239d3dd0d036a6dcd92 0x1c38479526a0798263542739ba6540b649181526430a296143a8b8075310b78792 0x8ccacbccddbd1dccd5cbdcddddccccacddddbdad0dda5cccadddddd5d 0x72a64513981a32c68b595302468a1c53647028b76ba57919a376790b42ac31852 0xddd7bdbddd9c8d47b8ddddddddddd0d0d4dccb40bddd1dddd88dbddd4 0x16435079a8278c29063b9213a40c8a67352b81509749a376b8ac5824b1712354c0 0xbdbd6ddbdbdd9ddbdddddd5c2bd6dddd1d2d5d4d0dc5cd2005a0dcdcd 0x1a495037b8273c8905ab1264c3859a08596b41803729a376b7ac3412bac1289460 0xd6bddbd6d2d5dc6d4d0cddd57dddd4d2cdddd60d5cdddd2dddddddc76 0x6073b9c1a8291ca0872542137586b952083b8150b7439c26b7ac549b1ac2a31460 0xdd0bddd0addd6d3ddddd5dddddddd4dddddd2ddd4ddddd0d3d7ddcddd 0x763ac1582b0ca6892b3410423587a90bc268187cb33a9566a70c54981b6137c4a2 0xd4d5bddd2baddd45d7ddddddddd0add91dd5dd0dddd59ddd2ddd45ddd 0x763ac1582b0ca6892b3410423587a90bc268187cb33a9566a70c54981b6137c4a2 0xdddd9ddd2baddd4ddddddd2ddddd0dd9d4dddd5bdddd9ddd2db44dddd 0x7439c1a82b0c96841b3513a27586ba5b02c81857b43b0726a70c549382c163a469 0xdddd6d4420dd6ddddddd5ddd9dcddd0dd9d5d9ddd7cdd440dd0d9ddd9 0x7496c135280ca189b632102689ba3c0752b8487a533675bcba4254901ac1037469 0xdddddddddddddcddddddd9ddddd0dddddddd7d9715ddddd5d6dddd2d9 0x7469c1582b01a6843b020379658c2517c238280a74ba96326a0c54971bc1035469 0x3dddbd4dd3ddddadbdddddddddddd7addddddad9ddaddd4ddddddddd5 0x18b3425c76aca2b93854376ab1450c0125845b84a08c712463c5701a76b3a2268b 0xd09d90ddd907d97d6d2999dddd9dd9c99dd9991dd29d999d3d7da9999 0x2643b9c7a589b4857c0a854a20cb7a9c02672068797a3c186423b953b4b45a8630 0x31d11d16dc1b156d5d1d016c11111121111c11d1ddd1d55ddd31d0d10 0x2643b9c7a589b4857c0a854a20cb7a9c02672068797a3c186423b953b4b45a8630 0x11d11d161cdb156d1ddd1d6c1111d12dd01d1d1dddddd55ddd3dd0d13 0x2643b9c7a589b4857c0a854a20cb7a9c02672068797a3c186423b953b4b45a8630 0x111d1dd6d1ddd51d5d1ddd6cdd1dd12dd0dcddddddddd1ddddddd0dd0 0x34608a7c1590a6c921577596128ac1438902374a985a627c42108039567385c6a4 0xbbbbb6bbbbbbb2bb5bbb2b2bbb0bbbbbdbbbbc23bbbbbbb8bb1bbb1cb 0x34608a7c1590a6c921577596128ac1438902374a985a627c42108039567385c6a4 0xddbdd6dd0bddb2bd5bbd2d4ddd0bbbdddbbddb23bbbbdbb8db1bbb1bd 0x51a420c96b34963ca1b2c2ab95736351674bc95ba06b4193a4527207413c869c2a 0x1d1886888780d82d8d0dd881dd08dd8dd8888dd8088dd8d887d088870 0xb4a176235808196047a57615302ba238564b538a474a92872ba9cb106981546c73 0xdd999d9cddcb9cd29bdcd3dd1ddd1cd0d1dcdc0dddc0900cdcdd1ccc9 0x1247ab5c86082a47c5b035b0741a68c91a561cb2643687226a154048a39b37275c 0x9dd393393d393909d9d9cd9ddd081ddd9dc99dd9375dd73d6d5b0d9dd 0x3b1a247c598905428b7cc27a41805835297b0c94b38b519309b67ac51628734012 0x606706666663666166dd61d6ddaddadd6dd7d61ad4d6cdd0d661add66 0x3b1a247c598905428b7cc27a41805835297b0c94b38b519309b67ac51628734012 0xd0d60d6d66a3d661dddd61d6ddaddaddddd7dd1dd4dd6dd0ddd4adddd 0x168723a4c9575264c938485a1b9c39a2376c1c536ab9c3776815924068158a7204 0xddddad2ddddd2d8ddddb4ddddd0d0ddddddd4b2bdd000bbdddddbd0d 0x168723a4c9575264c938485a1b9c39a2376c1c536ab9c3776815924068158a7204 0xdddbdaddddbddddddddd04ddddd0d2dddddbdd02bdd0d0dbdddddbddd 0x5c31a62489b269c8413a836ba94574205bc15c826b318499572a40b367a63c1c98 0x1d0007d00070d77770dcddd7d50dd01dd1dda7d0dad970ddc770bd17d 0x5c31a62489b269c8413a836ba94574205bc15c826b318499572a40b367a63c1c98 0xdddddadddd7dd7ad9ddcddd7d50dd07dd1dda7dddadd7dddcbdddd17d 0x5136742a8b096b28c74a43b27865a79b152a5c82091a08663a097954b3164b7321 0xddcdcdccd09ddddd3dddcddd5dd03dddc4cddadddddcc810cddddddc0 0x5136742a8b096b28c74a43b27865a79b152a5c82091a08663a097954b3164b7321 0xddd4ddddd0ddddd3ddddddddddd0ddddd4dddaddddd8d8d1dddddddcc 0xc986a74523b2b78a534648516cb732c5361a39b15a62b97823b4c7ac9194a88165 0x4009a000a70191010090100702000000400c000400000000710000 0x829a41753b63546921b77b981a5642a46b38763c98bc813a37205485b96972410a 0xddcdcdc2ddddcdcddddd0ddcddddd02dd1d015ccd1cddcd021d1ddd00 0x7213cb5640a6352ca4b970b495ac3a65c2b9791bc6049a56a73210328b87c35924 0x2ddd8888408888810889d814780dd7dd194d1dd487dd980dd41d8dd11 0x39c6284a579514a36828a156274b4031ba63075b695ab841687b029ca97383541 0xcdddddd1ddddcbdddcddddddd1ddd0dddcd8dc2d2dd2dcddddd2c1ddd 0x3a05b6214c9b7c204569541983c07bac623103a97273c6514258ab579c0a67b134 0xdbd8dddd7d8dd8888168dda8dd01ddbd86dd8dd976d28dd448dd9088d 0xcb90a3568474628b97537936852ca3c024ab657a4b94b02c8a7423b61a029c9635 0x1d2d111111dc111810dd11dadd0d1d7dd11d81dd1855111ddd1d12dd5 0xcb90a3568474628b97537936852ca3c024ab657a4b94b02c8a7423b61a029c9635 0x1d2d1dd1811dd1add1dddddadd0d8d1dd11d8dd118d5101dd17dd2d15 0x2a16b974c0396c05413a073b6c14549cb25a2a9b534c5611027363a20569a7b74c 0x8d8d88da510dd8da588d88d1808188d8888888dddd7258dbdddd8788d 0xc62031a497b4b796123803bc217a9147836ac46ab90762a9ba3280cb438c791620 0xd55d58d805dd55dddd55555add0555dddddd2ddc18d555051dd5d8dd1 0xc62031a497b4b796123803bc217a9147836ac46ab90762a9ba3280cb438c791620 0xdddddddd5dddddddddddddd2dd0dddddddd5dddd1ddd5ddd1dddd8dd5 0x6154c7839a793c5a16239582410c782465c0482c6a97316397b10b1535c9b4a28 0xd0ddbdddd1bdabd2dbd2d481dd0ddc7bddddd2addddadddacdd2ad2dd 0x2895c4736ab039bca1545c432a79b72bc468a268300357987a56190b54b2c6c493 0xdd8ddddddddd61dddddddddddd0dddddddddddddddddddddddddddddd 0x60b752a89c35792c43ba839ab2c67a350c96c85b60674b090743b623c8a7595842 0x4d1dd0dddddd8dddddddd84dd0d1d1d1d2dd1d2dddadd1d4ddd2add14 0x60b752a89c35792c43ba839ab2c67a350c96c85b60674b090743b623c8a7595842 0xdd0dddddddddddddddddd8ddd011d1d1d21d1dddddad4dd0ddd2add14 0xc5328614ba841cba359163a2b904ab038690c4928495a812659308cb5a4c631c2 0xd7927dddd7bddd6ddd77dbd7d7017dd77777797d726d17777ddd777d5 0xc5328614ba841cba359163a2b904ab038690c4928495a812659308cb5a4c631c2 0xdd9d7ddddddddddddddddddddd01ddddddddddbd72dd17dddddd77ddd 0xb39412875cac615378a2509a41b78c402a3b78392bc0ba2b47569c91a530528164 0xdda6ddd506d7dddd92661d9ddc1d6d90dad6ddd1261603608ddd8676 0x73b682405194516b98c319b60ca58427396808b537357c11409a5278c66b3a4b12 0xd1ddddddd9ddddddad2dcdaddddddd08d2ddddc7d04dddda9ddcdadd7 0x9b6a0413c583b5a7260116c594a20320a5949b428c36b458a16c20537b978cb46a 0xddd82dddddddddddddddddddd1ddd0dddddddddddddddddcddddddddd 0x438650c9b1a01ac59b68cb6a41859042b6a518249cba89313c46905683a25c372b 0xdddddddddd7ddd777d7d75271dddd0ddddd227d777d7d7d9dddd7dd97 0xbac0819365496c123548085c1634239b84a5b542a642a306879a30bc5a1b9c0c81 0xd0ddddddddddddddddd7dd7dddddd70dd1dd12ddd72dd2d7ddddcddd6 0xb51407c398209126485cc948326b703a8425b365c75916cbc24910a517b9a61843 0xd0ddddddddddd6ddddddddd8dd0ddddaddddddddddddd6dd2ddddddd1 0xc6b081429572517683b44a9c785b06c7a10842578c51ba309a84bc62b9465a7201 0xa0dd3dddd33ddadadd1ddddd3ddd9dd3d3ddddddd3dd2d6ad30dd31dd 0x2163a0b475c5098b4ac19462a30bc524c73aba726c735405c163909268b896a437 0xddddd9ddd8ddd90ddd8d1ddd51ddd0dd88dd7ddddddddbdd3dd87bddd 0xb4c501368729062c8543536b2c7809b7a36178b20c3519c9052467641c9b841235 0xd0ddddddddddddddd8ddaddddddddddda1adddddd2ddd7a8dddddddd1 0x43c0879ba12c869012739a1b840262ba537439bc48c45a728643573ca6169a9c8b 0xddddddddddddddddddddddddd1ddd0ddddddddddddddddd5dd2dddddd 0x526073ab89483a127496196437a50b5a892738567102ab99167cb0b461c835342a 0xdddddcddddcdcccddbdd2dc4d1ddd0dddd4ccddddddddddcdddd4cddd 0xa364c517b2801734c5267a4652c1830ca845209c68b8a5121837a647b3304ba57c 0xdddddddddddddddd2ddd9dddd1ddd0ddd5d95dddddddd9dd8ddddddd9 0xb96471a82c5ca95213080a48b1352cb52941873b51396a0c4ab6958046c2a09143 0xddddddddddd6ddddddddd2ddddd0dddd7dd3dddddddddddd1dddddddd 0x432b816a75c63729a5c854c781ab2a681c475c9816b49a036425ab5c72073438b1 0xdddd9ddddddddddddddddddddd0ddd2dddddddd0ddddddddddddddd21 0xbc85367249a86c02a9750374b5a697cb34a2409a62958b28c57a302416b367809c 0xdcddddddd31dddddd6dd2dd1d1ddd01d301dbddd6dddddddddddddddd 0x7c10b6328a43c54a6b29680b21754ba45780724a618163c730c158c0ab549cb312 0xddddddddddddddddddd9ddddddd7dddddddddddddddddddd1ddddddd0 0x5206439871b0b2387c49938c4765b4512a3897b508b16205924a60863c3b14c917 0xdddddddddd1ddadddddd2dddddddd0ddddddadddddddddddddd0dddd7 0x360a5c214981c862a9b545b390ca82185ab6390c64ac4294651b083617235b0a9c 0xddddddddddddddddddd2dd0dd7ddd8ddddddd1dddddddddddd4ddddd7
theorem inkColumns (i : Fin 57) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[45]! = planes plans 45
    rw [planes_of_ink inkPin (by decide : 45<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[46]! = planes plans 46
    rw [planes_of_ink inkPin (by decide : 46<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[47]! = planes plans 47
    rw [planes_of_ink inkPin (by decide : 47<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[48]! = planes plans 48
    rw [planes_of_ink inkPin (by decide : 48<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[49]! = planes plans 49
    rw [planes_of_ink inkPin (by decide : 49<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[50]! = planes plans 50
    rw [planes_of_ink inkPin (by decide : 50<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[51]! = planes plans 51
    rw [planes_of_ink inkPin (by decide : 51<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[52]! = planes plans 52
    rw [planes_of_ink inkPin (by decide : 52<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[53]! = planes plans 53
    rw [planes_of_ink inkPin (by decide : 53<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[54]! = planes plans 54
    rw [planes_of_ink inkPin (by decide : 54<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[55]! = planes plans 55
    rw [planes_of_ink inkPin (by decide : 55<57)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[56]! = planes plans 56
    rw [planes_of_ink inkPin (by decide : 56<57)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 57 at i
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
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨35,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨36,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨37,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨38,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨39,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨40,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨41,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨42,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨43,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨44,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨45,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨46,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨47,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨48,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨49,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨50,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨51,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨52,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨53,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨54,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨55,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨56,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 8 matrix strips i=true := by
  change Fin 57 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863687823888,#[0, 1, 4, 5, 2, 3, 6, 7, 10, 11, 8, 9, 12, 13, 16, 17, 14, 15, 18, 19, 22, 23, 20, 21, 24, 26, 25, 28, 27, 29, 31, 30, 32, 33, 35, 34, 36, 38, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]⟩,
⟨3021975871304193,#[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 39, 42, 41, 44, 43, 46, 45, 48, 47, 50, 49, 51, 52, 53, 54, 55, 56]⟩,
⟨3582863702569488,#[2, 3, 0, 1, 4, 5, 8, 9, 6, 7, 10, 11, 14, 15, 12, 13, 16, 17, 20, 21, 18, 19, 22, 23, 25, 24, 26, 27, 29, 28, 30, 32, 31, 34, 33, 35, 37, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 57 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 648) (decoded [7, 385, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 1156, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1552, 1568, 1600, 2180, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 4228, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 1156, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1552, 1568, 1600, 2180, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 4228, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 648) (decoded [7, 385, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact02P648
