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
namespace EFL13M33Three.TenCompact02P1544
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 770, 1544, 3073, 6146]
def xs : Array Nat := #[28, 44, 76, 52, 84, 100, 56, 88, 104, 1168, 1184, 1216, 4240, 4256, 4288, 2320, 2336, 2368, 4368, 4384, 4416, 2576, 2592, 2624, 4624, 4640, 4672, 644, 1156, 2180, 4228, 1284, 2308, 4356, 2564, 4612, 5124, 4232, 2312, 4360, 112, 2688, 4736, 5248, 5376]
tenPlans 0x1500a404a015000708842422111404902281220890428242111084841424902441210520288142114089044412809204884302141090260128092006802c00e00c805401a013005801c 0x300540090044021010408104042011004800b00540090044021010408104042010c10500240110084041020210086042801200880420204100860428012008804202080c0050024011008404101800a00480220108082030014009004402100c00500240110060028012007 0x1a7b5c9803270984562b8293c05b6b5192c41075c23a1676b70894b728c135946a 0xadd0dda0ddd3cd686ddddaaddd8aadcdddc0adddd4ddd 0x9a7056c418273ca4852b54130692a68192c815736230bc77ba0c92946ac1837405 0xddd6b32bad3d69dacddd441ddbd1dd534ddddaddddadd 0x1735b9c0a8290c52863442130a5ba68192b81b7064329c76b7ac54279ac153b610 0xdd60dd3ad3d646ddccdcd0dd95ddb74d0d0addddddddd 0x1c7406359a240c59867ba31067596c8194b81b05949ab672b37c540c5ac1232460 0xddd5dd7bdd3ad3d3d3875ddddbdaddd3ddddddd7dd3d1 0x197406c3a8270ca4652b12b356a8658a92b81b057c174692b79a589034c12a3b6c 0x9b53daddddd4daddd2dc30d9db3ddd0d3cdd7d80ddddd 0x1b729435a8c70ca9832b301ac9526c81a2b819754320b656b70c5407bac1829463 0xbd9d6a5ddddd4d666cdd595d23ddd34d0dddddddddddc 0x5b791634a8243c798a2b10a3c659a5840cb81b736269b307b04c55902ac2837461 0xddddd2ddcd965ddac6d09d0dd41ddd11acddd5dddd9d 0x5a7346c018240ca9873b591206cba68194b8452070259373b7a154b697c1832460 0x9dd6d1d9ddddb9dbcddc9d1d6ddcd2dcdddddcaaadadd 0x1475b6c908270c5986ab8a13605b6c41a23419b37803267257acb4b35ac1289460 0xadbdd03d4d28cddddcd7a0dddddd8ddd3ddd77ddd4ddc 0x197346c0a8270ca9862b32106a5b968152b81b704209b373b7ac4457a9c1239460 0xdddadadb5ddd45d3d6dc5dd56bd5d65cdddd5dddddddc 0x107546cba82b0ca98723821376a5a6b192c8160472350c70874c545b9ac1239610 0x99d6dd4ddd553dddc6dd9dddddb96dd3bdddddddddd5d 0x1640b529a8c9ac50862b8b13c05a6c9073b87153229a0676814ca4ba57c1239460 0xdd4dda3d7d3dcddddcdd7dd77d97ddb3b3ddbdbdddddc 0x13b057c9a82b0c458623521a7069a681729815b3793a7c0620bc44b02ac1839465 0xdd6ddddd6d3476d4ccdcddd7dd9d96dd5dddddddd4d91 0x1a7406c258940ca9872b8213765b5649a2b81b0a7239bc70b7ac55142ac1839460 0xd0d6ddd5ddd36ddd56dddddd6b496dd3ddd90dddd4ddd 0x3b59467018270c94825b2413c6596b819c48135b725a0370b7ac54a6b9c1839460 0xaddddddddcddd44ddcd7dd1d9d01d26dadc6d7ddd49dd 0x19704b25a8ca0c59862b5413cb709c81a3b81a735a320676074c5490b7c9831462 0x694dd33dd33dcd6b66ddddd6b2ddd7b3ddd1ddddddddc 0x1470c569382bac5687235a13760969810c4895b1443ab67a27bc0402bcc183946a 0xacd9d32bd73d4dd50dddddd0ddb9d7dda1ddaddd1d79d 0x5a7306c148b90ca3862b3712605c6c8192a81b5044329670b7a9545927c7a31860 0xaddddd2982b3cddb5cdd9d1dddd1dddd2ddddcdaddadc 0x1a7048c5b3270ca6892b3214065c65c1a2483b7549320672b71a04975ac831a469 0xadd5dd5bdd004d6bdd8ddd80dd03d99cdddddddddd1dc 0x1973b045a8240c59832b3012c67a4689a2b81b756a320c96b73c50152ac1899b60 0xdb66da2dddd66dcd7cd7dddaddd9d7d4dddd74dd4d4d4 0x1a590634b8270c34825b2413cb956c8493b81b735b5a9679072c56072ac183a460 0xa0cdddddddddc4d66cdd5ad9dd7ad2dd4d1dddddd1ddc 0x5039b7ca18240ca986377213a9cbac8152b8157062905376ba4c542b37c1239460 0xdd4ddd3bdd26dddaddddd91dddd1dddddddddbddddabd 0x50764cb1a8290ca4862b6a13c25b9c8152b81573423056769b7054702aca839401 0xdda932dd33dcddbdcdddd1ddbd1d7dbdddddbddadd9c 0xca3b4679182704a9862bb213c058a6817248561c7cb50372a74b14905a8c23a369 0xd4dddd405dddddd316d3d01d5db931dd9ddddd40dd4dd 0x1a7459cb38296c348a2b8213065bac0392b81b703b20967625c8a4a957c1357460 0xda5dd00dadd4d56ddd0dd0dd9dddd7dd0d1dddddd17ad 0x5946c1a82b0ca1842b03130a856b859702b2b09ac3ba9766270c843519c173846a 0x3dcd6ddd943dd4777dd7d976dd64d91cddddddc5d4d5d 0x7698c1a32b0ca1892b341320b589b0472c84250c773956a68b3c548019a1679462 0x6dd0ddd5d55ddab6d64d3addd5d9501cc7bddaddddd0a 0x79a6c1582b3c5089263a1b26058a804973b4a32c737a5698b72c546c1a01399480 0x9dcdbddd4d5dd7bdd64dd42615d0dd1dc37ddbddd4ddd 0x7406c3582b9c3b896054132ab586c54a92b4187a903ab692b7c8549017c123346a 0xddd8d2addd2dd9dd75da8d6d1561d0dca0ddddccdd70d 0x7438c0952baca18429531356b089579c62b4267ac13a9628b3ac540517c1327460 0xddd888bd4ddbddb6dd0d64a6098d691dddba8bdad47dd 0x2946c1a85b0ca18963051306758b893502b40b2a723ab678b7ac549012c1673469 0x3dcd45d5d4d77dc5d64ddd6dddd9bd1cd2da8d9dd4ddc 0x7456c1382b0ca589203413089562864072b4a19c727a93b6b70c34bca56132a589 0xddc6d2d9b5db57d8d353d9ddad95201dad75dd4ddc0dd 0x7456a1c82b0ca98421361372058a80976cb4a50c739c6126b70c54b31a92375489 0x3d50d2dabdabddbddd9dd42a1ddd2039ad95ddddd40da 0x1a7b5c9803270984562b8293c05b6b5192c41075c23a1676b70894b728c135946a 0xadd0dd3043ddcd686dddd4addd8aadcdddc0adddd4ddd 0x1ba04c7985273ca0852b5219ca68968b72c8153b72309c76b743541a29c8613460 0x446d0dd6dddd65b1dadd0dddd3dddd3dd30dddadddad 0x196405cba87b0c598624821a3750ac215398150374ba627680bc34902ac9321456 0x49ddd33dd33d7d2dd32db77dddb9d6ddd4317dddddbdc 0x1c7406359a240c59867ba31067596c8194b81b05949ab672b37c540c5ac1232460 0xddd2dd7b8d3ad3ddd3d35ddddbdaddd3ddddddd7dddd1 0x1b729435a8c70ca9832b301ac9526c81a2b819754320b656b70c5407bac1829463 0xd746a5d8dddd4666c4d595d23ddd3dd0ddddddddddd1 0x52a74163981a4862bc7093b674c19534670872532b14569071a38a0549a35b862 0xadc9cd5ddcdc3dc5dcccc53bcc66dbdbc2dddddcc81dd 0x17489ba3256092a567b4ca2314980527a38194567830467017a4c28b59986b03a2 0xddddddbd5d3ccdcc66bddd6dbc3dccbc0dddd1dd1cddd 0x1b7409c3a8290ca4862b5213706a6c8192b8135075629472a70bc4b90ac1873465 0x4bdadadd6ddd7dda4cdd34dd9d5d355633ddddbdaddd1 0x3a7049c518290c64872532107648a58196481b35723a0c76b73c54a250812c946b 0xdbbbddcba600d4ddccdcdd109b04bd9dddddabddddd9d 0x1973a605b8c70cb58a24321ac65bac8192b80b7164609372b79c145793c182a460 0x2ddddddd824d45d3526d55d93d35dd4a54d0ddddbddac 0x172a65340980a458b297c5428a630861347192b38a7c2394071c3960a58576ab42 0x7bb5dd3099dc76b3bb5dd6b3dcbdcdbdcbdddddd1d1d5 0x1a754930b8295c7682ab3412c65ba6c184b8169033ba5c00b7a854972ac1372416 0xdd6d4b0d8d4d3dcdd9cd0d52d65dd24dd2ddddd0ddd9d 0x1b7406c9a8245ca90827321a765c6c4810b81905b532b47b3820c4162aca579463 0xd0dab5d05ddd7ddd1c7d995dddddddd39dd6ddddddd1c 0x537409c1a6290ca387248210b65a9c215a681a057b294376a7c8549037c823160b 0x3ddd4bbddd46d2dd53ddb31b4db1dbbdddd6ddddddd9d 0x5b7306a948290a24371ba21306489c8152b415c8758a9679b70ca42c6701285b63 0xb1ccb38ddddda7d6d661d43d1d3ddcddd3dd2dd9dddcd 0x14b69052a7304872635a12657a98057268a1497c334820aa1869b031b8b5494672 0xdc9cca59c8cda3ccccccccc3d5dd9ddc83ccdd0cccddb 0x14b69052a7304872635a12657a98057268a1497c334820aa1869b031b8b5494672 0xdc9dcc59d8cda3dbbdcccdccd5dd9dddcccddd0cccddb 0x14b69052a7304872635a12657a98057268a1497c334820aa1869b031b8b5494672 0xdc9dcac9d8ddbbdbbdcdddd3d5ddddcd83ccdd0cdcddd 0x14b69052a7304872635a12657a98057268a1497c334820aa1869b031b8b5494672 0xddbcca5ddbdda3dbbdddddc3d5dd9ddd83ccdd0cccddd 0x1640b529a8c9ac50862b8b13c05a6c9073b87153229a0676814ca4ba57c1239460 0xddd5da3d733dc2ddd3527dd77d97ddb3b3ddbdbdddddc 0x5a40b3c718273c49802b0314b69865819ca8125a707c96a6a72c545a3981233460 0xddb3dda994bdb964d5dd7d1dd0d1dd3ddddcdbddd4d5d 0x5a40b3c718273c49802b0314b69865819ca8125a707c96a6a72c545a3981233460 0xddddddd9ddddddd6dddddddddddddddddddddbddd4ddd 0x1b285749306065297843c48a25790a51b8416372a3b46970284bca965801635ab2 0xbdaaddddbd3add0cd97d9d7bdc99ccdcc3dddddd1cdd1 0x1a73069548240ca9862b3217c05b6581a2b81a9574329c72b0ac54b657c3811a60 0xddd5d45d8dddddcbdcd9790d3ddddd60dddd0ddd34ddd 0x1470bca938274c508a2ba21306c83c8602b91b5866280379b74a54175cc1239460 0x44d4dddb55d66dd3ddd69d6dda5ddadadddddbddd7ddd 0x1a34059268706524798348b367150cb817512367a7a83941a0689524cbb03459c2 0xcbc2ddd6cddcbcdd9cb92bd9c9ccd950dd6d0addc0ddb 0x1a34059268706524798348b367150cb817512367a7a83941a0689524cbb03459c2 0xdbd6ddd6cddbbddd99b92dddc9dcdc50dd6d1addc0ddb 0x1a3b46c05824a609852b0c13265b458172b8a591723a9c70b74c54b69ac1233a60 0xdddddd2989a777dbdc6c79d7dd0ddd6dd1d67d4d1d4dd 0x1c7b9305a8240c59872b5210963b6c8192b81503743a0676b7ac54bc2ac1839460 0xddddda3d8dd4d765d237ddddddd9dd4dddda7dddd4dd1 0x3a7906c518470ca9862b341b9056a5819cb816b074329670a73c54b25ac183a460 0x2dd5dd5d8d49d5dbd6277d162db1dddc2bd277d2d4ddd 0x9c7406b1a8275cb486210b936251a68192c81075623a147507ac94c72a8cb39460 0x4cdb552d53333bdb44dbd4d5dddd0dd3dd9addddddb9d 0x1a490635bc240ca9782b6213c0583c8192b8167044b65722b7ac54905a13ac8439 0x9dda2bcdddddb57d778d5d7ddd5d6d03d3bdddd0dda81 0x1a490635bc240ca9782b6213c0583c8192b8167044b65722b7ac54905a13ac8439 0xddda2dddddddd5dd1d8d5d7ddd7d6d0dddddddd0ddad1 0x1a7c4395b62305a9862b528bc076a681c24b1076873901562a4c5475ba8a3194c0 0xd4dd2dd0ddb8dddc1239d0dc30d9d7ddddc9ddddddddd 0x9b540671a8270c34852b8a139654649172b9852b7a2856c0b712c4c3ba9ca34160 0xdbd303d0ddaddad6dd5ddd10dd1ddddd0d2d0dddddd39 0x1a590634b8270c34825b2413cb956c8493b81b735b5a9679072c56072ac183a460 0xd0dddddd8dddd4d66cdd5dd9dd7ddddd4d1dddddd1adc 0x1b7946c5a8290c54876bc213a850a68132b8150372390c79b7ac04b026216a9413 0xbb45d330dd2db64dd6d734d36d04dcd3ddad7dddd4ddd 0x36704259a8b705a9862bb413c05896815ac81bc3702753b6b74c54907a81a3c162 0x614dda246ddddddd9321dd1d1dc1dcdd9d2ddd46dd40d 0x1073459ca8b90ca3852b3417c65b6b81ac521b957938c6760bac47025a14239460 0x40dadd8dd37d665d29dd4ddddd8d54ddd8db72d4dd1 0x1a7356490829560487234c13065b968102b81b2a723abc79b7ac55c6a714839560 0xcdddd0ab8d3dd5cd1cddcdddd4d4bdd492ddddcdbdddd 0x3a690b2158490c64872b4213c650a8c792b31650725ab47908a654a0b1c382196c 0xdddddddd86d7d7d6ddc71dddbdd185ddddcdddd9d3dd3 0x1a35067948270c548a235413c6b8648a72b81b23929cb675b7ac9410238130c9a5 0xa03d5ddbbddd94d3d4dd90ddd75dbaddc29dddd0d470d 0xca3b4679182704a9862bb213c058a6817248561c7cb50372a74b14905a8c23a369 0xd4dddd405dddddd31ddd991d5dd531dd5ddddd40dd4dd 0x1a7604c538270ca9862b62135b985c8192b419783b38967627ac54b72ac1a35410 0xa0da0dd99d4d3dddd24d9d00d9ddddbd5d5d000dd4adc 0x72a64513981a32c68b5c530248a1853647028b76ba547919a376790b42ac31852 0xd6ddddd69949d6c7dddddddd4cbddddcdbddddddd0d0d 0x16435079a8278c29063b0213a4c8ac7352b81509749ab376b8ac5824b1712354c0 0xb5cddddbcdddbddddddd99d5dddd5c0ddd9d2dd6dddd1 0x176340c8a9240ca9762b361a02c8ac1872b8459072305676b73c549a21c1538460 0xbb4dbb25555dbd4dddddd98dd5dd5ddbddbddbddd48d1 0xa5378429161948ba623cb235074134278b02986a16459a79065cb30c8153a4b72 0xddddddddddddc7bd9ddddda7ddcddcddcd6ddd1ddbddd 0x769413b052825846cb30795483b0b2861430c1563b38c6907195a297454ca682b1 0xa1aa2aacaa02daaa5ada0dc1cadd1ddaddad0d9d9ddad 0x97b4052a8c628b3604c79650c38bc7a56409238a5ba26147c49389b6845b71027a 0x4dddd1a8d3dd7d118dd2da5d13d10ddd0dad1ddddddd0 0x2973a154c8b43876b5a9265bc31a4951ba627a95b861b434a32c929378876c6175 0x600c0c0c88cdc10c0c0d00101000000600c0400000000 0x7813c29ab4628a36c14b796b34cac24b3697548611a9084873a9c61725c2b098a3 0xd5ddbdbd550b15bddd0ad0550d50dddd1d5ddd0dddd2 0x7813c29ab4628a36c14b796b34cac24b3697548611a9084873a9c61725c2b098a3 0xdd55ddd055ddbd5bddddadd52ddd0ddd51d5ddd0dddd2 0x432b0798c159c128ba37458cab27953108b42c783b3c7a104956a254871953b02c 0x6065dad6167660a66a766d6ad6616ad96d66d160d6d66 0x432b0798c159c128ba37458cab27953108b42c783b3c7a104956a254871953b02c 0xd0ddda6dd66d06addd7dddd0ddd16ad96d6dd160ddd6d 0x1c73ab06485238c64b576b403518014cab962a41535872b718a5c2b698c03732a4 0x9add1d99c8d9792c92ddddda2d99a99090d9d9dddd9d0 0x1c73ab06485238c64b576b403518014cab962a41535872b718a5c2b698c03732a4 0xc9dd1dd9c8ddddd9dddddddadd9dd9dd90dddddddd9dc 0xb79634ac210903752a1c521c8ba3c4b7321b095a4a52c963197264b60c60973745 0x6d841888d8814488d88a88da8d58d8858d8dd8dd8d8b0 0xb79634ac210903752a1c521c8ba3c4b7321b095a4a52c963197264b60c60973745 0x6d841818dd88448ddddaddd8dd5ddd858d1ddddd8d8b0 0x94c3b62875a50687134b3b9a7c125a2b174748ac915624c395c8b49a6cb2708a13 0xd8dd60dd0d61dddd6d12ddd2dd1a10d00605d0dd00d 0x2b187a645093a0c987b47145ca263624958b7952605139a3b184620b1a638ca947 0x8dd6d8d3dc5c4ddd2dcdddddad4dd5d7d0dddd0ddd1dd 0x6791c3b5482534bc2189b908c463c4658718206359631251b5470973842ca7096b 0x1aaadddcaa7adaad22aa0a20abda0daddaa0add1ddaac 0x6791c3b5482534bc2189b908c463c4658718206359631251b5470973842ca7096b 0x77aadaaada7adaad22aa0aadaadaadaadaa0add1dddd0 0x6791c3b5482534bc2189b908c463c4658718206359631251b5470973842ca7096b 0xaaaddddcdd71ddadd7ad0a2dabdd0daddda0ddd1ddda0 0x1065742c98b50762938bc639b148b1784598c1243bc502958316067043b9a7652c 0xd3aad9dadaa3da7a2dd2dda3adda9d4adaadadddd017d 0x1065742c98b50762938bc639b148b1784598c1243bc502958316067043b9a7652c 0xd7dddd4dddd3dd7ddddad2dddddcdddddddddddad0ddd 0x86abc732450374a156b2805ac1b2316b4058c6a2124b76083549b0a712c857361a 0x9919099dd92199c99dd92d99799c59d39d49dd0dd9d9c 0xb276305984c19864253c4c93b76502c368b4713b95701b88b926a460c9c1285723 0x2aaadaa1a7aadaaaaa15ada5daa725daada0ddad1ad0a 0xb276305984c19864253c4c93b76502c368b4713b95701b88b926a460c9c1285723 0xdaaadddda7ddddacdadaddd5d1a725ddadd0ddad1ad0d 0x36c1b024a9705ba49c672589c7ba067893146328a253907a53cb80764bb86a4c52 0x58ba118ddd5975dd1dd8448d111d92d5d1c3110151111 0x8c509a234717014c3ba534b0582a719a4c8a582b936758c7184b2c0b499a0512c3 0xc9d01bdd660099dd2d6269db6d3c12d2d0dd76dd6d616 0x42bc80751a90a2b869c55bc4a698149c2765394a872190a1a2b6cb83540c784b72 0xdd3dddd3dd7ddd6dd00d38dd07d36ddd37d1dd01d3ddd 0x870a26351b41b305264a64908b25178945ab2675845186a1ab3790a4b729387930 0xa927cdcccddcccddddd3dc2ccccdc7c3cccdcc01ddcdc 0x9a805247b164b32a567827680153a0435979b681418a37479506329ab1430b68a2 0xdcc0cd13c1bcc5ccbcc3dcd62dcc5dcdcccccccccc0dd 0x68902b5473c52c47830a6412cb7950431b7639281975bc80a56c8624b1c8799432 0xddddadda3db0ddddd0dddddddd0d9dddd1dddadddd5dd 0x4126b5c3a98a371b5298c234895b95764ab4ca81329c86a3a61897b4210b56235c 0x6ddddd77dd8dd5766d7ddd0d5ddb5d0ddd0ddd0d1dd4d 0xbc42683a097871056492b049765389a5c6036cba4ba258c40731c82b913759c46a 0x2d170dd15d29d510d1d3dadc2dd5cddd1d722d8d0ddd1 0xbc42683a097871056492b049765389a5c6036cba4ba258c40731c82b913759c46a 0xddd70d95ddddd5dddddddddc2dd5dddd1da1dd8d0dddd 0xa71048c693593704512bc4a0b35156ba9401c9a3238c59715769a0673448b7a8bc 0xd2ddddddd1ddb2dbdd8ddddd8d6ddddd22221d01d0ddd 0x678143c9a5080ac517496014acb9c5a3479687534983ba0b0c6276904282ab1753 0xdd22ddd2d8dddddddddddddddd9dddddd1d3d0dddddd1 0x7451a0b962c60c842b19a90713cb29b87417546ba6c24b1ac218909653584a7c80 0x8ddddddddd3dad3dddd8dddddd15dd3dddd2dd0d1d375 0x4796bc2a130a0c62189b4908bc621763ba84a8530392c8a4901b77a5c6643128b9 0xddd7dd313dddbd8dd7c2d20dd252d55dd3000075d7d5d 0x4796bc2a130a0c62189b4908bc621763ba84a8530392c8a4901b77a5c6643128b9 0xddddddddddddddddddddddddd8d2dd5dd3dd0d7dddddd 0x691824ac05b1075ac298cb7025684ab9675c963a181469b512c7687b34ba974582 0xd72dd0d3d78dddd3333ddbd2dd3dd2ddd0d4d1ddd0ddd 0xb598120a3c430924851621cb748a35c4871b75c403698401069582cb9ab3675792 0x6dda1dadd7dd611adddddadd2da7dcd61d69d0d1d3add 0xb598120a3c430924851621cb748a35c4871b75c403698401069582cb9ab3675792 0xdddd1dddd76dd0dadddddcdd2ddddcddad69d0d1ddadd 0xcb87612503a0a8b532165c4378120c2b1765b4a620837a9a74c686c519b04c8a3b 0xddddd9ddd37dd1dd1d9d9d3dd4993912ddddd9dd904dd 0xcb87612503a0a8b532165c4378120c2b1765b4a620837a9a74c686c519b04c8a3b 0xdddddd1ddd4ddddd4ddd9ddddd9d3dddddddddddd0ddd 0x39416bc8a50b867c425a30a5846c507b629347a89859cb4a3619209326bc754018 0xdddd02d2ddddd0ddd07dddddd1dcddddddd1dddd1dddd 0x39416bc8a50b867c425a30a5846c507b629347a89859cb4a3619209326bc754018 0xdddd0dddd2dd9dddddddddddd7ddddddddd1ddddddddd 0x5cba7641082610bac739572b834048276035962b33a4c16584c170123ba5bc678a 0xdddd0dd9dbd3ddd910d9d2cddd1dc23d9da9ddddddd2d 0x5cba7641082610bac739572b834048276035962b33a4c16584c170123ba5bc678a 0xdddd0dd0dddddddd1ddddddddd1dddddddd9ddddddddd 0x53ac1b76048497028acb58c0b7a646c3870ba51367a285945683901c2643bc2a71 0xddddd0ddddd96d4dddddd2d9d9ddd1dd2dd21d9dd0ddd 0xc0a547938268520b6a43ca1425960693412c3419687935ac65a210a85b2c877104 0xdddd089d0ddddddddd7ddddddd1bddddbd1bd6ddd0ddd 0x49756a32c8b890c32ba7430bca5783c56ba46a7927b98a5145920874693c156b23 0xdddd8cddd1dddddd11d02d26dddddbdd2d0d1dd1d0dd0 0xb637a452980a7520918321c94370c0ab65838a4b071b5982c1b3583c677a594ac2 0xdddddddd6dddddddd9ddddd6ddddddd1dddbdd0ddd6dd 0xc940b12536839125ab04c274b6857365820c894b39814a0307c2bc174629375891 0xddbd0dddddd0dd6dddadadd8dd5daddd5dd1dadd0dddd 0x5469b012ca3a2bc641375c312068a43c7b054061396a217a5b2c7375b94c9b9064 0x7ddd8dddddddddddddd17dd18d2d0d8dddd0ad88d8dd8 0x3604b91c785250689b473847591028471697136cb3021c96025ac482cb53789b64 0xdddddddda0ddddddcdddddd1dad19dbd2d5dd0dd0addd 0xb7368c0154ac64182a75180b53a2ac4872b5072bc796ab4a53162bc63448c90867 0xdd3ddddd425dddd3ddddd9d0dd29ddd9dd93ddd1dddd0 0x1c67923a5b0bc34702a64630275ab0375915c481a6a1c7254b19ab6c8993c62734 0xd9dddddddddddddd8dddd8d22d8dd2ddddddddd1dddd0 0xa926704b51838796b145a1b4627530976b1a285948532641ab37593a0278c40869 0xdddddddddddddd1dddd4dddd0dbddddddddd1ddcdddd0 0xa83c42b5601b135642782039c145b845ca9a56842b069c710a387a89233b9451c6 0xdddddd79d0ddddddddddd6ddc77ddd2dddd6d0d1ddddb 0x4c5128b36a76031285a748057ab37b9368ca40b5665c748a7bc034c16280293915 0xdddddddddad9dddddd9dd2dddddd9bdd3dddddd1dddd0 0x5496c3a7b87acb48162cba0249319608730872a3253187173a5bc46bab065582c 0xdddd9dddddddddddddddddddd924dd2dddd4d9d1dddd0 0x5962ac4301b04ab716c95c1b78a60c29b7a65849b9503240163a4cb6232597471c 0xddddddddddd1ddd2278d3d1ddddd8d8dad7ddda0ddddd 0x69871ba435037049581bb87a4165192063ab63a590658a3134785b782990722a64 0xddddddddddddddddddddd2dddddddadddcdcddd1dddd0 0xc659738b4a3b175469c86ba0479430c7910873abc814569b6134a562bc0593178 0xddddddddddddddddd5dddddddddddddd2dddddd1dddd0 0xc659738b4a3b175469c86ba0479430c7910873abc814569b6134a562bc0593178 0xddddddddddd2dddd5ddddddddddddddd1ddddddddaddd 0x8b603a7241930426ca97a14c9827918453787532b0a7c963914b20b6216c4b830a 0xdddddddddddddddddddd2dddddddcdddd5ddd1ddd0ddd 0x201873b69c57895063b431c594b609c572462cb75b32418416978827a050c981c3 0xddad1dddddddddddddddddddddddd3ddddd2dddddd6d0
theorem inkColumns (i : Fin 45) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<45)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<45)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 45 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 8 matrix strips i=true := by
  change Fin 45 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863687823888,#[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 26, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 8, 7, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 20, 22, 21, 23, 25, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 45 at i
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
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1544) (decoded [7, 385, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1284, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 4736, 5124, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1284, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 4736, 5124, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 1544) (decoded [7, 385, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact02P1544
