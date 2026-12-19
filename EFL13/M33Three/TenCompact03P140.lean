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
namespace EFL13M33Three.TenCompact03P140
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 140, 385, 1538, 3073, 6146]
def xs : Array Nat := #[532, 4116, 548, 4132, 580, 4164, 1044, 2068, 1060, 2084, 1092, 2116, 2576, 5136, 2592, 5152, 2624, 5184, 52, 84, 100, 276, 292, 324, 56, 88, 104, 4624, 4640, 4672, 772, 4356, 1284, 2308, 2564, 5124, 2568, 5128, 2688, 5248, 2816, 5376, 4612, 4616, 112, 4736, 4864]
tenPlans 0x4c025000709044812a00b00a402a02810a08a0228112085048820c1248122090801a00b00380a2049022806402a00d2880a40a102882820a10422111104842440a10520882448120892028214 0x300540090044021010408104042011004800b00540090044021010408104042010c0450024011008404102041010600280120088042020810208043021400900440210104081030014009004602080c0050024011008404101800a004802201080600280120088028012007 0x14736509a8270c29563b9213c0856ca81b34b4187a583a977b02c1426a9c723460 0xdcbbdd062adddaadd5dddddd1d6dddac8ddddbcd5d2ddd1 0x1b790635a82907548c2b2013c6854c8ba561ba123c6268479b71c54025a1793b60 0x4cdddddddadd6d58dd3d7d0adddd7d0cddaddddd7ddddda 0x1b2460c5a89705a6892b92130685ac561374b1380c7470989b7ac24b12ac2a3460 0xd2d384ddca3dbcc4ddddd7dddddd43dc8dd6ad5d68dd6d7 0x1a706459b83403a9862b2913c7854c8b5369ba187c6230976b10c54a297c13246a 0xdcdd70d6ab0ddc5cd7ddddad2d0ddddc0a570ddd7dd2dd1 0xcb740369a82903a7852b201ca6856c8513a4b9187c5432970b12654b79cc037461 0xddddd461dd05b3d4ad590dd2dd2d43dddd1ddd7dd3addda 0xa198624357248395b76354b9708795602a8013642a712b60a84238a7b41395c61 0xbccdcccacddcacccccccdddccc0cc6ccccbccccccccccc0 0x1b430a9258c705a9c62b2c1369856c83a179b418097587360b76c14b25ac135460 0x6d057d50ddddbdcddddd7ddd2d2dda863d0ddcddd6dd7da 0x1a3046c758270ca4862b261390859c851b64b518a4726538ab79c1407b3c2a9460 0x9ddddd94addadc4dddd70dddd2ad2d0c5dd9ddddd9dc7dd 0x1073b695a8270594362b9643ca854c8513ab19280c72807607b1c5416bac239460 0x4c7dddd4cd2dabdc467ddbdddddd4d8cdd641ddb2dad6d2 0x14735690a8c70549823b2913c6854c8b3569ba670c8238960b14c51275aca94463 0xdddaddddcadd6cd217bddbdddd4d1dd4d0dddddaaddddda 0x137450a928676a94805b201ab6855c801ba9b9123c6238676b71c54925cc73a410 0x7cdbd4ddddd33cc8dd7d7dd9d7dd734bd9d3d2dd5d3dd9d 0x1a7346b058940a856c2bb213c6895c981342b4187c6239a70a17c84925ab523460 0xdcddd20dd53ddd93d677dbdd1d77dd9c60d77ddd5dd2dd1 0x14b37509a8274ca9860b20639b85ac861309b41256712598c0726a4b753ca3846c 0xdcddddd64a344dd8d56db7d4dddd4ddddddbddddaddd7dd 0x18634bc9a5290c67852b201376bc9c851374b41876529a87601a9c403bac237460 0xddda70a40a35bddddbddddda12dd2dd7dddaa3dbd5addd1 0x1a794035b82703a4892b9013c6846c8b2354ba185c7650989b72c54072ac1a3460 0x6cdddd6dabdd5c4d6dd7d7d2ddd17ddcd5dd26dd6dd6dd1 0x14b95607a8270349862b6013c985ac852379b4685c223a971b7ac54b29ac153460 0xdcd3ddadcad4dcdc7ddd1dd4d1dd430c5d0aad2ddddd7d1 0x176350c9a82405a9862bb2130a854c823179ba180c7430986b72c15b49ac127460 0x455add57addd7ccddddd7d5adddd4dd7d93d5dddadd47dd 0x1a4386c9b20407a3862b92c07185a286517cb4185c6130452b79c5490baca37068 0x3d2b730ddbd5bcddddd5dddd0ddad637dd59dd5d1dddd2d 0x19a30475b8c70c49826b2013c6856c8b1379b218547a37986b71c54025aca93410 0x6ddad9dd4b3ddc4344d50d0ddaddd409d60d3dcaadd2ddd 0x167942c0a8540589362b921307853c85ab41b4187c6a25376b10c7497bac139462 0x3ddbdd06ca26dccdd2ddddd0dd6dd3dcddad57d6ddd8dda 0x107943b8a6c704a9c32ba81b29653c285b49b51a7c6857026017c44390ac2b1458 0xdd6d6004ddd5ddcdd275dddd1a7dd3d28d5dddddddddd6d 0x1a534679b8c70964a52b2013c6854c8b16a9ba185c728a390b79c549253c7324a0 0x350dd0d4cbdddcdd4d7ddddd2ddd4d8dd9049ddd66d2dd7 0x41972356a82a3461795315b7a898945206707a45261b6c208a3959248610b3741 0xbdcddcbda6dddddddcccddd7dddddbcccccddd770dddddd 0x167340c9a82407a9863b281390b54c8ba169ba125c9537966b24c14075ac135760 0x3dddd60dca35dcc367bd2d4add7ddddcdddd3d7dddddd8a 0x1a734bc065260c84392b2413758c9c8ba364ba17586956a76210c54928ac138479 0x9ddd7d0dd8dddd48d7ddddd0270d4bdd00a40d7bdddddd1 0x20634ac9b5840c5987ab9213a68c5c8b137ab0187a626a977b14c545032c253461 0xd4dd7dd1db35ddddd6d1ddd4d8dd0dddd016d8dd6d4ddd2 0x1ab506c9382704a9362b621390853ca82479b81a7c9465977b02c54b05ac183a14 0x5d747d0dcd5adccddddddddd0a21dddc8dddddddddaddd1 0x1a7345c0b82705a486cb96130285ac851264b9481c7279386b01ca3a2b974ac460 0x3ddb76040b2abdcda7ddd7dd2d1ddddcddddd2dd5dddddd 0x1a7356c0b84705a48c2b92136b854cb56132b918ac60324721ca58407ba79a3360 0x7ddd820daddd3d2dd7ddd7dd1d719ddc806dddd95dadd9d 0x1b730569a8270ca986232a139c859c8b13648420176235970a6bc14c15a7283450 0xdcdadb50ad0ddc5dd57d077b7ddaddd6bbdbddddcdddddd 0x1a605bc938240ca9862bb21c07853c875a49ba18567432966073254b29ac1a346c 0xdddd4d3d032add6d4d7dddbaddd1dddd79533d5bdddd2d1 0x1a790bc3682403a9862b2b1390861c8b53a967285ca432986a02c54705ac197413 0x4dd64d05cad5dcc44dd5dadd0dd11ddcdd6ddddbdddddd5 0x147506c9a82c64598a2b20a3968531850ba4ba187c9432967b12c5406bac173460 0x3ddbdd3dddd4d4ddcdc90dd26d2d439ddd0ddddd1dddddd 0x183546b9a7290ca7852b241c6a759c851b64ba17036032854b329509c7ac483460 0xdcda78ddaddd633dddddddd2dd2ddc7bddddddd4addcdd6 0x1a7306c9b42709a38526b24906856c85a324b4170ca168972ba0c547b3ac103468 0xdd2d739dc8dadc5dd7597dddd7dddddcdddddbdd1ddddd1 0x74a6c1583b2c5a834b9212b6058a439b0268187cb93a9456270c546c1a31329460 0xdcdadd5dd3d46d9949dad7d87dd7ddd0dd0dd1dd3bcdd8d 0x7936c1482b0ba436c095104c8532b0274c98185c732a928637b054b01a2163946c 0x65d5d6addaaa54aa9ddddddddad7692dd5add1dd6d947a4 0x1b534679a8c70ca48329a213c6856c831b79b958047027381b7ac5096bac254460 0xd4d5d264ddbbdc4d42dd1dda4d12dd4dd9ddd6cdddddd22 0x165308c9ba490ca4862ba013b7854c96b372b518726652972c10b74039aa130468 0xddd57ddddd367c2248d5dadddddc4ddc87d4d3d65adc6d1 0x142306c9a879ac648523b21376854c560378b01876a83a9792bac14025a1b3c460 0xd2ddddd0dad57ddd45d9bddd1ddd4ddcdd04dddbdd7cdb7 0x1b3049c568290ca4382b2a1304859ca81b74b812547257966b70c59a2b7c60341a 0xd3d67a6d060d7dddddd5ddad46dddddcdddd33d66ddcdd1 0x1b3049c568290ca4382b2a1304859ca81b74b812547257966b70c59a2b7c60341a 0x33d33d6d0d0dddddddd5ddad16dddddcdddd3dd66ddddd6 0x1b790635a82907548c2b2013c6854c8ba561ba123c6268479b71c54025a1793b60 0x4cdddddddddd3d58dd3d0d0add9d7d0cddad3ddd7dd3dda 0x3a1958402671a84926700236b8947643259805a43b1289c701a7b371596b3a5642 0xcbcd1cc5ad5aabd6bccc0dddadd1dccccccdd55d88ddddd 0x167504c9a3240ca9762ba213b08c6c281b49ba18309835976b71c54025ac723468 0x5ddb35d6dd565dd54d8d0ddad76ddd0b89ddddd67dddddd 0x3a1896204571a7598264042b9837674352980253ba984bc6a70153170b696a4152 0xc1cdbccaaaa5bdd8ddccadd1d3ddd6dccccdb0dd6ddd3dd 0xba73490615280c34752a9213c0676c5813b4ba1804529a876b7c814b32ac237490 0x7cddddd40a25a94ddd8ddddd196ddd0cdd1dddd9d9ddd62 0x1a706459b83403a9862b2913c7854c8b5369ba187c6230976b10c54a297c13246a 0xdcdd70d6ab0dd35d47ddddad2d0d4ddc0a57dddd74d2dd1 0x504326c9a81416a9872b2c931687ac830b67b472059164370b7ac5592bac183160 0xddd44d10cad7dd585d49dd54d12add9d3d09addddddcd9d 0x3a1864205971ab598476034679b897352648026a41581bc901a7b539ba48576132 0xcdcddcbaa5daad3ddccc0dd7da0d3cc2cc2ddddd5d3bb0d 0x974b810a352b07a48623a51329843c8b157949180a6032976ba2c547c5ac037468 0xd6dddcd6dd2ddddddddd7bd2cdddd7d0dd6dddc6012cb51 0x1473560bc82a0c69852bb01369879ca51364b8125a747a98b015c74a2937c38460 0x9ddd84d50c24d4d36addb0dd1d2d4ddd89dd3d2ddddd2d6 0x41892653a72a763518b3571a9b6950426780b2a14ca1b24974586870b30364a51 0xdcccc89ddbcdbd689ccc9ccdd39c8cdd4ddcdd0c9cccddd 0x1a3046c758270ca4862b261390859c851b64b518a4726538ab79c1407b3c2a9460 0x3ddbddd40ddaddddddd30ddd12dd2d0d5dd9ddddd9dc7d1 0x1073b695a8270594362b9643ca854c8513ab19280c72807607b1c5416bac239460 0x4c7dddd4cd2dacdca67ddbd9dddd4d8cdd6413db2da9dd2 0x1073b695a8270594362b9643ca854c8513ab19280c72807607b1c5416bac239460 0xdc7dddddcddddbd34d7ddbdddddddd8cdd6dd3db2da96d2 0xa1972435681a356892434205b876982405705b27814c8b6971ab31a37660a5942 0xd1dd1aadddd6dddddddddcdadc9d0dcddbdcddd9dccddcd 0x417a2653982a436b917381a97b6968204570513ab245bc87190b3803a42a46651 0xcdcddccddbd4546bbccc7d8ddddd8cccc5cd0dddd28d2dd 0x1a7346b058940a856c2bb213c6895c981342b4187c6239a70a17c84925ab523460 0xdcddd20d050ddd93dd770bdd1dd7dd9d60db36dd56dddd1 0x1b3946c0a85c0a39862ba21507891c852b7464385c7275081b73c0496bac193612 0x9dd37b0bdddd7bddd6d2dd44ddda469d576ddd6ddddd5dd 0x1b3402c9a87c935a802b6123a789ac805b72b9760c519a376b74c5412b3c138960 0x4dddd4d04dd57dddadd5dd4d266d2dddddd4dd5ddd45dd1 0x19638a05b4243697802b2013c6857c8b1a09b9185ca42a676b02c54975ac937438 0xddddddddddddddddddddddd21dd2dadd3dddddddddd7dd1 0x14b37509a8274ca9860b20639b85ac861309b41256712598c0726a4b753ca3846c 0xddddddd4dd344dddd56db7d41dddadddddd2ddddaddd7d1 0x107946b5a8c70c94862bc413a98535861b49ba085762ca371b7c9549253c03246a 0x2ddad230002dddd9dd7717dd2710d30bdddddd2696d26d1 0x41973652a82a3641879318a7b9659206487078a62c532cab180969a5240743b51 0xbbc1b4b4bdd4b3dbbcccd1ddddbddccdc5c4055db3ddddd 0x1ab346c9082405a986239213b7856c87234ab4087ca23597ab17c545269ca31460 0xdddbbddd0ad5dccd1d7dabdd1ddbd60c7707ddd6d6dd1dd 0xa1745362981a23b97853b8254976942058708a9314612c57a1093804b6b315a42 0xdbcddccddddadddd6dcc7ddddddaddbdc6cbd4ddddddd6d 0x1b4906c5a8243569872ba213768c1c8b0679ba6803743a5801b2c54915ac923316 0xddd47950cdddddc3ddd5db4add2d43d7d50ddddb9d2ddd0 0xa67054c913240389762bb21390a56c281349ba185c903a976b78c54b05ac237861 0x75ddddd6cd06dc7d6d8ddd4add6ddddcdd1d87d658ddddd 0x1b796025a8340ca93627261309855c8ba369ba18047280956b71c545c9ac237460 0xd44ddd5ddadbddd4d47d7bdad2d1dd8dbddd33cddd1cbda 0x176350c9a82405a9862bb2130a854c823179ba180c7430986b72c15b49ac127460 0x465a6d57addd7c63dddd7d5add6d4ddcd93d3dd6ddd47d3 0x341a95026872a916847508316cab764352980241365a2bc4b0879371ac59386b41 0xbdddddb9dddbddbddcddd0924dd0a5cddcad7dd4dd4092d 0x3a1890542671a4867590057398649456237802c1a36b23ca8a7194b4a130976b52 0xb1d1bbbdd2dbbbd87cdc8d0ddd8dbccddc2dd0d58d55ddd 0x3a1764205982489b71a506513b979a562387025314a814c2a706939b0848a65461 0xbbcdbcdddddddd4dbcccd7d2d3ddd4bc6bc6d03dbdd2dd2 0x1a534679b8c70964a52b2013c6854c8b16a9ba185c728a390b79c549253c7324a0 0x3d0dd0d4dd0ddddddd7d0ddd2ddd4dddd904dddd66d2dd1 0x107546c9a8240a59872ba21396b56c821539b0183c723a985b7ac1467bac235480 0xd74d3d6dcb083cdd4ddddd041dddd3dc00dddd7d664ddd1 0x107b5629a84b03a986276413c7859c8ab5428a106c5432b97502c1490b6c18347a 0xdd533dd0dddd4ddcddddddddddddddddd9d92d56ddddd91 0x307946c5a82b0c5486172413678c5c8b13498a1073b93a2702b1c549a57cb93460 0xdd2dd9d00a0dddd957b10dddddddddddd567da66d1dda8d 0x14530769a8250ca986232613c08b9c8b1364b218047632585b40c14920a7ca3b69 0x5c5addd47adb74ddd7bddd7a1dddd7ddb9dda77dd7ad7c1 0x1a740639582b0c43862792146085568b23c4901876a2cab8971ac54025ac1b3460 0xd77dcd5dddaddd34ddbd9ddddddd4dddddd3d7dd5da3d91 0x3a1964250871a2b69785042b589765274398013a5b7981a4a07385b10642693b62 0xcccd1cd6dddcdd48bdcdddc1dddcdbcddd4c30dddccddc4 0x167340c9a82407a9863b281390b54c8ba169ba125c9537966b24c14075ac135760 0x3dddd60d0a35ddc367bddd4ad2dddddcdddd327dddddd8a 0x1b724965a8c40ca6872b2913768c59abc348b438067820560b72c51c95a9a32460 0xd7137d5d9a3ddddd6d6ddb113add136dd5dd3977ad1d4d4 0x1b724965a8c40ca6872b2913768c59abc348b438067820560b72c51c95a9a32460 0xdd1ddddddbdddddd1ddddd1dddddd36dddddd9ddadddddd 0x1a740625b8340ca9862b296370853c4b15a9b81706a259380a71c549c6ac238460 0xd7ddd93ddbdddd5ddddddaddd2dd4ddd8d69dddbdd4cddd 0x1a605bc938240ca9862bb21c07853c875a49ba18567432966073254b29ac1a346c 0xdddddddddd0a0ddddd7dd0bdddddddddd95ddddddddd2dd 0x18652bc0a39c03a9862b241379059c81a374ba027c6035976714c2452bac138860 0x56dd6dd8dadddddddbdddd4dd16ddd57ddd4d8dbd48ddda 0x1b4206c9a85405a9862b2913058c3cb61579ba18067824364075c17b95ac2a3460 0xdddadd37daddddddddddddbd1d42d3dd8ddddddddddddd1 0x6cb34129870705a4812b241396059c81a564ba781c0250376b79c54b03ac253a68 0x3dd5dd9dd8d5dd4d6ddad74ac2dd4d0cddd4ddd1d1dd17d 0xb7803a41569603145a89a5281b90b619243542a9186b87a060759332b7c64583b2 0xcc0cd772ccc777cc7cd2d0dcdcdddcc40c2ccd1c4d1dd1d 0xb7803a41569603145a89a5281b90b619243542a9186b87a060759332b7c64583b2 0xdd0dddd2dd0c77dd7cd2dcdcdcdddcdd0ddddd1ddd1dd1d 0x892035b467a5749312b616072b845ab694381a873b92485b901864570a3a136c92 0xddc2dcd37ddddddddccdd0dadc9dcccdcdccddcddddd019 0x324597ac60b16a09245ca43b79060c2319576c9237b857a16a415301bc4b365729 0x8408d5d2b88887dddd81dd8182ddddd88c8dd2848028bdd 0xa8b9041c563923b1658c1645bac0058946acac52b483c892a92b600423831b6715 0x777dd73ddddd73ddd7ddad0dd1d7d7777747d72dd772777 0x812c793b504c4103b7653b5289469b568c1768547304238cc6b7a10a4792c5a93b 0xdd0ddaadddddaddd9d6ddd0ddddddddddddddddd99ddddd 0x43b872016c5827095bc360c5b7143519c48746125b9b86213087ca476a295833b0 0xdd4adad3ddadaddddd9ad0dd1addd21ddda946dadd1cdaa 0x4b71093825c7c8b095131085624c3942b506527c64bc417317b8630cb583694892 0xaaaaaa8addaaaa91aaa8aa0aaa1aa9a32aaad9a6a98aa6d 0x4ab956073826a70183b918392475564982371342a062ba48a0875b5167361b995a 0xbccdbcdddc2dcd0d0d0dc0cdd2cdddcdddccdd2cdccdd1d 0x60b53a2c14725409ca3bc8a695b1673a1409c219a73b562147c501b7683032456a 0xd8ddd8ddddd4dddddd2ddd0dddd8dd8ddd18dcddd8dddcd 0x4308a217c9b28c906a7b706a4c1894b31ac671a2b43cb8209436580872c63b9941 0xddd5ddddddd9ddddd25ddd0dadddddddd51dd5ddd6ddddd 0x4b51c27690a01c563b79a91724833780964c6a47580483a21035c9ac6952c58147 0xddddddddddddddddd2ddd0dddd1dddddddbdddddddddddd 0x4b51c27690a01c563b79a91724833780964c6a47580483a21035c9ac6952c58147 0xddddddddddddddddd2ddd0ddddddddddd61dddddddddddd 0x47c8ba93605a63c7b98554923c06074a29b82c5ba7956a400839b64728c51672b3 0xdd0cdddddddddddddd1ddddcd1ddd11d1d2dddddcad2d1d 0x5c04a316928089c673244562b189cb92516a186a3024395850a1cb84a09cb74b63 0xddddddddddddddddd7ddd0dddddd8ddd7d31ddadddddd2d 0x697ab258304053ac742b476b3c5809683b2a851b6c9325474087a969acba9170c3 0xdd0dddddddddddddd1dddddd1ddddddd8ddddda9ddd5dd2 0x8a9c7134502c506a137929057643a1c4768087213653a5c4089264c85962ba9017 0xdd0dddddddddd4dddbbdddddd1ddddddd632ddddddddddd 0x5194c72b63ac4692b738870a942637512bc02c8591b34a5668149b37ac5c916487 0xddd6ddddddddddd0dddddd0ddddddddddddddddddddddd2 0x60594a8b7c3702c839b49b3462caca2b34760547a636789b9c137ba205c6541082 0xdddddddddddddddddd1ddddddd0dddddd20dddddddddddd
theorem inkColumns (i : Fin 47) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[45]! = planes plans 45
    rw [planes_of_ink inkPin (by decide : 45<47)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[46]! = planes plans 46
    rw [planes_of_ink inkPin (by decide : 46<47)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 47 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 47 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨2722152257434128,#[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 42, 43, 44, 45, 46]⟩,
⟨3582863687823888,#[0, 1, 4, 5, 2, 3, 6, 7, 10, 11, 8, 9, 12, 13, 16, 17, 14, 15, 19, 18, 20, 21, 23, 22, 25, 24, 26, 27, 29, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
⟨3582863702569488,#[2, 3, 0, 1, 4, 5, 8, 9, 6, 7, 10, 11, 14, 15, 12, 13, 16, 17, 18, 20, 19, 22, 21, 23, 24, 26, 25, 28, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 47 at i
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 140) (decoded [7, 385, 1538, 3073, 6146])) (decoded [52, 56, 84, 88, 100, 104, 112, 276, 292, 324, 532, 548, 580, 772, 1044, 1060, 1092, 1284, 2068, 2084, 2116, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [52, 56, 84, 88, 100, 104, 112, 276, 292, 324, 532, 548, 580, 772, 1044, 1060, 1092, 1284, 2068, 2084, 2116, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 140) (decoded [7, 385, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact03P140
