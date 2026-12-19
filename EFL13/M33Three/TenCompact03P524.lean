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
namespace EFL13M33Three.TenCompact03P524
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 524, 1538, 3073, 6146]
def xs : Array Nat := #[52, 84, 100, 1044, 1060, 1092, 2068, 2084, 2116, 4116, 4132, 4164, 56, 88, 104, 2576, 2592, 2624, 4624, 4640, 4672, 5136, 5152, 5184, 1156, 1284, 2180, 2308, 4228, 4356, 2688, 2816, 4736, 4864, 5248, 5376, 5124, 5128, 112]
tenPlans 0x1c2811404a8052026012805802a022090844822210a08484a2050828212409104841480a2050801a00b00388224092028844412205088842420a01900a8034 0x300540090044021010408104042011004800b00540090044021010408104042010c0450024011008404102041010600280120088042020c10086042801200880420208102060028012008804202080c0050024011008404101800a004802201080600280120088028012007 0x1a945673082905a786b32614c7853c8b1a409182cab629472a10c34395acb05476 0xd0dbddcdcc8c4d1dc36b9d06dddddbddd0db0d9 0x1a750bc9382903a4852b271306856c891a4ba180c95329676079c1452bac7a3460 0xdd4445d6c4636c4bc6d7ddd57ddddd4db3dd2d7 0xa1972435681a356892434205b8769824b705b27814c8316971ab31a37660a5942 0xdc69acdaa9dcdcdcdbcdccdcdcdcdccd9cdc9c0 0x1a735609b427059c862b9413cb856c8b413ba180c7462a702170b57935aca30468 0xd8ddddcddcdd9dd6cd8dddd49dd649d360d5ddd 0x1b9346c0a82706a9825b201396855c8ba31b4187ca0352677b1ac54025ac139460 0x7b5d4996cd8cdcddcd6ddddddbdddddddadd2d4 0x137450a928676a94805b201ab6855c801a9b9123c62380476b71c54925cc73a410 0xdd34d7cd68dc9c43b9d7d4dd7dddd932ddd5dd7 0x1a4956c7382902648cab2c1376b53c8ba91b01576a2308479b1ac54025a2138460 0x9b8dadd368dddc4ddd6bddddddddcdddc3ddddd 0x147306c5a8270ca3862b20cb69856589134b2185491329674079c57025acab3460 0x4ad34ddd5d84dddbd4d9dd9dddd9dd9bdddada7 0x168920c5a43704a286b3b21394856c14a92b8105ca9384076b7ac57025ac139216 0xbadd6ddd5ddcdc00cddd5ddd6dd4bdd8dadddb2 0x103247b5a8cba354972694a3c6856c801b290187cb2306176b9ac54578ac923410 0xd0d2d6da528cd517d67d580addddd9dddd7ddad 0x1a7346b058940a856c2bb213c6895c98132b4187c62390670a17c84925ab523460 0xd5d2adc0ddddd91dc067796ddbdd2d7dd7d577d 0x1a79064b3c240359862bb013c9854c851a9b26871a43a627a710c50b791c423408 0xd85dddd3ccd3d526dd85ddddbdddddb7d375ddd 0x19638a05b4243697802b2013c6857c8b1a9b9185ca42a6376b02c54975ac937438 0xdbddd7cdc4dcdd5acddd5d3ddddd7ddddd7662d 0x1b7348c5a92402593acb271369855ca8b39b4180c62069a7b170c54529a273c468 0xdadddddddddddcadc067d6807dd6dd6d706dd07 0x145307b9a82705938a24b219c6059c87134ba107c64358a762b1c54529acb83460 0xda84ddcdc8d4ddadc6ddd00addd7ddddbdddddd 0x3a7051c9b8270ca9862b9b1302856c8b5a49a185370374686b74c54925a1ca36c0 0xddd4d6dddd6dbd6dcdd7ddd57dd4d94dd4dc2dd 0x1a794035b82703a4892b9013c6846c8b2a4ba185c76509389b72c54072ac1a3460 0xdbddd6c6d9dcd4ddc5dd7dddd7dd6dd692d6917 0x14b95607a8270349862b6013c985ac85239b4685c223a0671b7ac54b29ac153460 0xda4dddcacc8c4dd3cdddd0501dddddadda2ddd4 0x1b304675a8290574862ba613c4852c8b791ba183c993a0282b17c59605ac103b74 0x2dd0ddc5ccdcdd5d7ddd50ddddddddddd70d0dd 0x19a30475b8c70c49826b2013c6856c8b139b218547a372686b71c54025aca93410 0xdbd996dd4d6cd454964d50d00d0d2dddadcaddd 0xa1692354872453ba17631867495a7526b8094b3281625a480a374910b587a3261 0xccccbcdccccccccccccccdcccccccccccc04ccc 0x41896235a72a37469183c187a9696504b801b2657b853429702a31a34580b6c41 0xc5d4ddcaaaa5c5ddddccc5ccd7dccccc9dd09cc 0x1a27506943870594362b9243b0866ca8174b9180ca60a127c7b18525a49c453360 0x7add5dcdcd3c8cddbd2dba3ddbdddddab1ddddd 0x3a1764205982489b71a506513b979a562c7025314a814732a706939b0848a65461 0xcddccbbddbbdd4d4cbdddb6dddddddb0dddbddd 0xca738690154957a4362bb213c78646281acb8590ca902537ab70154b761c853462 0xad52ddddddd1d61dda290d81dcdddd4d80dddd4 0x1a734650b8940ca7862b923c07515c8b132b9180670728563b12a549c2ac953460 0x4b8addc5addd56d6da6dddd6ddd2cd7d9dd7ddd 0x1c530649b8290c47862b20135784ac86134b42856923a6971b0ac509ca7c2534a0 0xbbddda5add8d56d6d7dd9ddd9ddaddabda54ddd 0x1a534679b8c70964a52b2013c6854c8b169ba185c728a0390b79c549253c7324a0 0xbd0435dcd4c3d5dd9d7d8d0dddd2d4dd9dddd4 0x41972356a82a3461795315b7a8989452b707a45261b638208a3959248610b3741 0xc6cccdcdac7c8ccbcccccccccccccccc7c70ccc 0x1b740239a8c40ca975269213ca851ca86b2b8a07964589376b17c5402b9c123360 0xdd5d0dd3dddc35ddddd3608d0d4dddddd7cad71 0x1ab406c9758703a9658c925346016c281349018ab7432b687b18c5092bac4a3260 0x7da2dddda5dcab13cd2dd2dddddd299248ddddd 0x1b724965a8c40ca6872b2913768c59abc18b4380678205360b72c51c95a9a32460 0x1adddd759d3d3dc3d5d6d6dddbddd5d97d7addd 0x1a7356c0b84705a48c2b92136b854cb5612b918ac603296721ca58407ba79a3360 0xddd2d7d0ad8d62ddc07ddd86d7ddd9dd9dd57d9 0x54b306c9a7270c49862329136085ac85194b41270623a567b71ac54029ac8b3461 0x7a4d1ddadddc45ddcd6d10d60ddd78addad5dd4 0x16790254b8c403a5869b921bca85ac8b521b1470c6438572607ac32197ac139460 0xd3d0addc8dc757ddadd4d0ddddad4ddbddd9dd 0x1a7506c9b3490c74862bb21360854c852a1ba1879623a9457b10c54029ac137468 0xb8d2ddd0d3dc7d4dcd8d9d5ddddd2ddbddd57dd 0x1a790bc3682403a9862b2b1390861c8b5a967285ca432b786a02c54705ac197413 0xdd5d54d0c45c5c7dcddd5dd6ddddddddbdddd11 0x1a7049c6b82903a4852bb213078465821a4ba187c9239c787b16c54956a03ac460 0xb5d5dd560ddc7213c6dcd0ddd0dd536bd65dddd 0x1b795604a8340c79362b92136785ac8b132b01874548a0967b5ac159c2ac239460 0xdad2dd5adddd7ddd0ddd48d0dbddc2addac772d 0xa1893245671a6385b293582076b9546208074ac31671a4c90b1a581ab33596742 0xcdbd9bbddddd4b4cc4ccc4cb9ddcccccccdccdc 0x1b6542c9a807069c852b921306854cab132b7180c36305a75b90814762ac2a3b64 0x4add45d4dd8d9ca3cdddda859d4dd9ddddddddd 0x1b764350a8270ca489269210c6853ca12b8b17809a8056326b7c594923ac173410 0xbadd4673d9dd3533bddddddddddcddddddda2dd 0x7956c1482baca9860b5213b26584048369b2a84b5c9a0376b70c54c71951329460 0xddd3d0cd46dd8d7dddd3dd3addcdd8613d6ad3d 0x7956ca481b0ca4865b93132085a48093c2b51bac92364b79278c54901a73602468 0xddb326d40dd0dd7dddd3d6ddd7daddd5d0d6cd1 0x1a9356c078270c64932b2413098c5ca8134b812a672379a87b10c54b25ac568069 0xddd459d00d4da616da6dda8ddd4ddd4d5dd57d4 0x3a7456c0b8140ca9862bb21307856c851a9b018739439068ba1c754972ac253460 0xbd9ad47dd4ddd5d6cd2ddd51ddddd297dcddd2d 0x1b730529a84705a4962c9243a085ac83142b9180672859366b7ac14b75cc2a3360 0xddbcddc5d6dc361ddd5d7d06d7ddd9d9dddddb7 0x142306c9a879ac648523b21376854c56098b01876a83a54792bac14025a1b3c460 0xda5dd32ddddddd1ddd5dd7d0bdddcb7dbd7dd7d 0x1a7946c0382c07a9362b6403b9853c582a1b81a5622679357b10c44029ac183467 0xdd5dd940d98dd4dabd5dd58d7bddcd9ddd21dd4 0xa18625349724731b69a36c718b59a602c8053124a947182a083b497286ab45631 0xc49dcbb75d67845dddd5ddbdd0dddbdd67ddddd 0x1b790635a82907548c2b2013c6854c8ba91ba123c62684379b71c54025a1793b60 0xda4dd4cd58dd35adcd6350d00d06dd4dddd6dd4 0x1b790635a82907548c2b2013c6854c8ba91ba123c62684379b71c54025a1793b60 0xdaddd4cd58dd35ddcd6350d00d06dd4dddd7dd7 0x1a945673082905a786b32614c7853c8b1a409182cab629472a10c34395acb05476 0xd0ddddc5ccdd3d1dd36797dddddd7b7dd0dd0d9 0xca790615b84903a4867b2613c0854c85193b5782c02395479b10a74026ac732461 0xbadaddddad83a643da6ddd51dcd62dd26dd7ddd 0x167504c9a3240ca9762ba213b08c6c28159ba183098359676b71c54025ac723468 0xd8d5d7ddddddadddb948d08d0bd4d99ddd97dd4 0x3a1896204571a7598264042b983767435c80253ba984ba36a70153170b696a4152 0xcd5dc1ddd89dddd6ddd2d9d2dddddd90db96ddd 0x107346b9a8c40ca9852b921376854c56132ba180672305960b74c14925ac7a3460 0xda52dd7dad86a51dbd5bdd6ddbc82ddd7dcddd2 0x1a706459b83403a9862b2913c7854c8b539ba187c62305476b10c54a297c13246a 0xdbd06dcdcc8cd5ddcd7ddd05ddad299d60d70dd 0xa1952346782453a789636c75b4889506c7034a1b26817241980b42b9c60573a51 0xddd9adbdb7db3dddab2ddadddd2d34add09dddd 0xcb740369a82903a7852b201ca6856c85194b9187c54325670b12654b79cc037461 0xdd541dd3a4836dd3dd351dd10dd3dddddd7d2a4 0x157346cab8240c59862b921367ac4c8b153ba180952308675b14c74972ac239460 0x5b8dddddd3ddad10dd6da006dddddad7ddddddd 0x3a1864205971ab598476034679b897352c8026a41581b23901a7b539ba48576132 0xc5acad6baddddd4c2c4dddd20dd4b0dd4dd50dd 0x167352c9b80b0c748623981a50c76c13ba2451209790a8b66870c3492ba1c37465 0xdd4ddd5ddddd3dd2ddd7d48d7ddddddd6ddd6d4 0x1a7956c0b837058496cb9043bc854ca8532b2681c713a9260b79c84572a2139460 0xdaaa44dd0d2a2d26dd6d7ad607d6dd4d65d1dd1 0x41892653a72a763518b3571a9b695042c80b2a14ca1b284974586870b30364a51 0xcbd8cdd76dd4d68cccd6dd4d9dd2dddddd09d7d 0xa1972435681a356892434205b8769824b705b27814c8316971ab31a37660a5942 0xddddaddad9dd5ddddbddcddddcdcdddd9d5d9d0 0x137450a928676a94805b201ab6855c801a9b9123c62380476b71c54925cc73a410 0xddddd4cdc8dcdc43b9d7d3dd6bddd932ddd56d7 0x1a4956c7382902648cab2c1376b53c8ba91b01576a2308479b1ac54025a2138460 0x9bdda45368dddddddd6b77ddddddc77dc37dddd 0x417a2653982a436b917381a97b696820470513ab245b7287190b3803a42a46651 0xdbdccccccb9cc6ccc5cc58bdcc8cc5ccc0cdcc8 0x147306c5a8270ca3862b20cb69856589134b2185491329674079c57025acab3460 0x4add47dc5d8cddcbd4dbdd9dddd9cd9bdddada7 0x1a7346b058270ca463824013c625658213cb91574a238067071bc54a758ca29960 0xdd8d9d9d58c2dd1abddbdd9bad4d9db9db9ddad 0x1b4306c5a8245c79862b2563798c6c8b091b21a0474281350b7ac54569ac137460 0xdddd03ddd8dddddddddddd30dbddd5addd7dddd 0x1a7346b058940a856c2bb213c6895c98132b4187c62390670a17c84925ab523460 0xddadaddddcdddddddd677d6ddbdddd7dddd57d4 0x5b374629a1090a64872ba013c6854c8b192b9183c620a537ab70c546793023cb18 0xd8d7d7cddcdc3ddd2d6dddd1dd41dddddd52add 0x1a79064b3c240359862bb013c9854c851a9b26871a43a627a710c50b791c423408 0xd8ddddd3c9ddddd6dd65ddd6bdd6dd976379ddd 0x1a4302b758c705a4269b2413c9b56cb8a79b1982ca83564770a9c540651c132480 0xdddd03d5cddcddddd9dddd8dadd26dd2b36dddd 0x16754ac23b0c07a986249213ba853c861a4b4980c60359671b72c54502ac739468 0xddddddddddddddd6ddd72ddddbdddddddddddd0 0x1a350679b82709a4562b9213b0854c8a176b7180c62376480b9ac54c628a253410 0xddddd4ddddd3dd16dddddd5dddcdd9ddddddddd 0x1b7348c5a92402593acb271369855ca8b39b4180c62069a7b170c54529a273c468 0xdddddd4dd9dddcdd60d7d68071d6dddd7d6dd04 0x3a8041b5c7940ca7862b9213c7854c57a12b9317a62905376ba4c84025a9823460 0xddd268dddddcdd6ddddbd0d60bdd2ddd6dcdddd 0x41973652a82a3641879318a7b9659206c7078a62c53214ab180969a5240743b51 0xcdddcbbddbdbbd8dd5ddd4d8ddd3ddd58d5bbdd 0x1a704c65b82703a4825b291306856c15a39ba187c58302677b0965492bcc793460 0xddddddd6dddddcddadddddddddd9dddddddddd4 0x13b96570a8c705a4862b9210cb856ca517847183ca23509769b3c1492baca23460 0xdddddbb0dddddddddddddd0dddd8dddddddddd4 0x1b395670a82c05a9862424136785ac8b574b7183c64390272b1ac54905ac1a3469 0x2ab4d9c0dc8dddddd06dd0b6dbc6dddd630d0bd 0x1b304675a8290574862ba613c4852c8b791ba183c993a0282b17c59605ac103b74 0x2dd0dd4ddddcdddd7ddd50ddddd6dddd6d0dddd 0x341a95026872a916847508316cab76435280241365a2b5c4b0879371ac59386b41 0xdd4ddb9bddddcbd5dccddcdad09d0ddd47ddd0d 0x2743a6c591810c39865b6b4c90829c851a20a18267162b582b7035403bac9a346c 0x4dd3a3dddddddddd7dddddd77dd0ddd87dddddd 0x19a30475b8c70c49826b2013c6856c8b139b218547a372686b71c54025aca93410 0xdd9996dd4d6cdd54d64750dd0d0d2d9dadcaddd 0x19a30475b8c70c49826b2013c6856c8b139b218547a372686b71c54025aca93410 0xdddddadddddcddddd6dddddddd0dddddddddddd 0x3a1890542671a48675900573986494562c802c1a36b2315a8a7194b4a130976b52 0xd2bbcbdbdb6bdb7cdcdddd728d0dddd7ddd88dd 0xa1692354872453ba17631867495a7526b8094b3281625a480a374910b587a3261 0xdddddd9cddddddddddddddddddcdddddddd4ddd 0xca738690154957a4362bb213c78646281acb8590ca902537ab70154b761c853462 0xadd2d3ddddddd6ddd0d90d31dcdd9d0d8dddddd 0x1ab04967582703948a2b9213c0846c85134b5187ca235a68760ac14902ac2b3465 0xd5ddddc60cdc64136dbb7d5abd99d7bbdddd7dd 0x41972356a82a3461795315b7a8989452b707a45261b638208a3959248610b3741 0xcddddcd8dd7ddddbdddcc6dd0dccdd6d7d7ddcd 0x1b740239a8c40ca975269213ca851ca86b2b8a07964589376b17c5402b9c123360 0xdd5d0dd3dddd6dddddd370d51d4dddddddddd7d 0x197042c5a83c03a45926a21376854c86139b6185c7932075ab71c54b298ca37460 0xd9d4ddddd4ddddddd2d5d0ddddddddd9ddddbd 0x1ca30672984705a4862bb21390856c82139b918ac72356480b71c54b65ac9a3402 0xdd5dddd5dd0dadd6ddd7d4ddddcd7ddd9dd00dd 0x1ca30672984705a4862bb21390856c82139b918ac72356480b71c54b65ac9a3402 0xdd5dddd0dddddd4dddd7ddddddcd7ddd9dddddd 0x1a7356c0b84705a48c2b92136b854cb5612b918ac603296721ca58407ba79a3360 0xddd2ddd0d3dd6d4dc0dddddddd4dd9dd93d52dd 0x54b306c9a7270c49862329136085ac85194b41270623a567b71ac54029ac8b3461 0x7dddd3ddddddddddcddd10ddbddd7dddddd5ddd 0x54b306c9a7270c49862329136085ac85194b41270623a567b71ac54029ac8b3461 0x7ddd1dddddddd5dddddd10ddddddcdddddd5ddd 0xa1893245671a6385b293582076b9546208074ac31671a4c90b1a581ab33596742 0xcdbd9bbdd8dd4bbdc4cdc4cb9d8ccddccdd7ccd 0xa1893245671a6385b293582076b9546208074ac31671a4c90b1a581ab33596742 0xddcddbbddddddd4ddcdddddddd8ddd8dddddddd 0x15b8c94203626704b3854b3c8a9659837c1416c3907182b556ba23972ac41b56a8 0xddddddd6ddddddddddd2dddddddddddddd1ddd 0xc796035a41b3504ba69701a49c5636ab1c45c4ba821c23b9056987813767439b0a 0x8d77dddd8d77dddddd2ddd1dd8ddddddddd0dd 0x7086bca4931b0942ca86c486931aa6b4179c7b8301317a905941a806837c2b6254 0xd5222d5ddbdd5d025d250d1dd0cd2dc5dd55dd 0x7086bca4931b0942ca86c486931aa6b4179c7b8301317a905941a806837c2b6254 0xdd5d5ddddd5dddd2dd252d1dd0cd5dcddd2ddd 0x7086bca4931b0942ca86c486931aa6b4179c7b8301317a905941a806837c2b6254 0x5dddddddddddddd0ddd2ddd1ddddddddddddddd 0xc120a5384763a48657b2527b840a718c634c36a8514b350220ac79974a1c1b5628 0xddddddddddddd6bdddd2ddddd9ddddd1dddd1d 0x924c03617a85b0c6a41201a73b6c56c289a2b96a474795b15a20890c1b435c74b6 0xddddd5d3dddddddddbdd1ddddd03ddd8278d1dd 0x7c54ba92683bc1964a5062a07895b89a37405c93a87654c2842b3c0b215c6b7a89 0xd1d4ddd1d4dddd30d11d2dd3d101ddd2ddddd4d 0x4520893c716709cb85321b62c49373596484813256179502476c030a6b58ba2c19 0xdddb8ddadddddaddddd2dad6ad0ad1d2ddddd7d 0xc827a569b1357a86302bb17c9a6296814cac2568303b51920ba791c4a787832596 0xd0ddddddddddddddddd2dddd4dddd1ddddddddd 0x1689c0532b730b9867c570b2895c65c4239241587c378160b67951c923a014bb68 0xdddddddddddddddddddddddddd0addd2ddd1ddd 0x7a49856310b1654b08ca089c376bc182a79a746b3267b35c1049a39a8b55c14986 0xdddddddddd2dddd5dddd3d2dd0d2dddddddd1dc 0x1ba5734268c2496c58ba5c9671a3b8167c317a62432ca3b4b4958a3129859cb746 0xddd9ddddddddddddddd2dddddddddddddd1ddd
theorem inkColumns (i : Fin 39) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<39)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<39)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 39 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 39 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582859661292048,#[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10, 13, 12, 14, 15, 17, 16, 18, 20, 19, 21, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 36, 37, 38]⟩,
⟨3582859676037648,#[0, 2, 1, 4, 3, 5, 7, 6, 8, 10, 9, 11, 12, 14, 13, 16, 15, 17, 19, 18, 20, 22, 21, 23, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 36, 37, 38]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 39 at i
  fin_cases i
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 524) (decoded [7, 385, 1538, 3073, 6146])) (decoded [52, 56, 84, 88, 100, 104, 112, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [52, 56, 84, 88, 100, 104, 112, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 524) (decoded [7, 385, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact03P524
