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
namespace EFL13M33Three.TenCompact05P524
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 524, 769, 1538, 3073, 6146]
def xs : Array Nat := #[1044, 1060, 1092, 1156, 2068, 2084, 2116, 2180, 4116, 4132, 4164, 4228, 1296, 1312, 1344, 1408, 2320, 2336, 2368, 2432, 4368, 4384, 4416, 4480, 2576, 2592, 2624, 2688, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 1284, 2308, 4356, 5124, 1288, 2312, 4360, 5128, 5376]
tenPlans 0x1500a044421210508a024411208504a40510284141094049024412105402901440a108c045022411104c025012409102c01500a40510842411204901444221110488142421110848414 0x300540090044021010408104042011004800b00540090044021010408104042010c0450024011008404102041010602280120088042020c0c0050024011008404102040c0050024011008404102040c0050024011008404101800a004802201080600280120088028012007 0x14635c09a82b0ca8752420c31685417ba3268157a43809b752ba914926acb73460 0xdadddd7d7ddd967b9d8d5ddd9d6cdd0d0dddb9ddd9ad6 0x17534609ac290c64852b201ac6b54c8b162b6781a93058b71203c54925aca83410 0x378d8ddd5477dd8b9dddddbd9ddd7dddd4dd9d3da83dd 0x3ab670c1582c41a9762b241309859c85012b8537a538096462a4c74921aca73460 0x6ddddd6d77dd9bdbda850d0cdd185db0d94cdbdb6dddd 0x1ab867c9503c07a98b23294b06854c358725103c68370951621ac0492bac1a5468 0xaadd3dddd47ddbdd9a95d2ddda57bdb1ddd2dd4d34dd1 0x147306c9a82b08a736242c106a854c89512b0197a487b963123a9c452ba0b38460 0x3dd9953d7ddd9dd75ad3556dd55d6dd6cdddb9d3d95dd 0x647301b95c2b0c458723c923068546951bba60175735a9182b048c49a71c2a3460 0xd8d11ddd7d1ddddddd9d1dad8cacd2addc1ad9daddda6 0x197306cab82c07a4856b241307a59c861361508ca73829b42b0ac54917ac293410 0x4bb785d7dd9dddddaaddddd5ddddd6dbdd6dd9db25dd7 0x147506c9382b0c796824a91307854c85612b81063435a9681270c549b2aca03467 0xdd5ddddc6d6cddd79d95ddbdd7add2dd7ddcadddadddd 0x1a7806c93b2b0ca986232413708c9c83a132b1065452b9871b7ac54926ac573460 0xaadddd876d6d9d6ddd006ddd8addddd7dddd5dd859d75 0x9a7346c1082b07a48516541307291c869b2a568cb9b035672b71c54971ac283460 0xdd0d88dc9d6ca4ddda4dddd5d2ddddd065dddd4d2dddd 0x1a24065938c70ca3862b4239c0869c8b156a3701571549820b14c54926aca23b60 0xbadd8d8b1bd5dd2ddadd6bdd7dd8db2dddd7894ddddcd 0x173645c0ab2b0ca47523291306854ba89c28573a0738096c9210c6462b1b1a3478 0x98dd9d6da4dcdddd9dd89d8ddd8dc1ddd4bdd94dd5dd6 0x5a7406b938140ca9862b2b13c0659c86a16051a7323849b7ab74c549012c273806 0xddd2ba877ddc9cd7ddddddddddd81ddddddd2addd5dc5 0x5a73b9081c280c74b621261347b59c18a327518ba83509646ba2c52971ac493460 0x6ddddaddda94dbdddd4b0dd0dd4cdd040ddc49ddd9ddd 0x107346cb58240ca9862b2813b9a69c8514241a07673569b8021acb49276c083375 0xd55d8ddb70dc9d6a70d56dddad5ddd5bd9acddddd1ddd 0xca730819b42b061987239543c6874c5a21ba710c2238a9676b701c49250c503468 0x5ddd5addd0d1ad8ddd5add8d9d98d5dd1d4d5ddd5d02d 0x197346c0b82c06a4852ba41376859c8b132b0a17853809b7297ac14916ac23b460 0xdbddd5d75ddd0d6d7d0ddddca6dd52b0dd6cd9ddddd56 0x1a7465cb032b0ca98724201379859c8b1a2b1637a438b9572a76c14906ac235468 0x48d38ddc56dc968dd00d0d5dddd8600d09dcbd6ddd65d 0x647052b9a8cb0ca98524971306854c85a36a321b842809376b7c15497cac173460 0xda11dddd513ddd21dd0105030d935dad2d2d1ad71dcdd 0x1b734609a8270ca9845ba61340854c82132b58079035b9681274c569cbaca73460 0xddadd5dddddd97d79d92ddd5daddd2dddddcddddb9dcd 0x1a7306b9582b0549872c921376854ca5236ba0178235ab780874c14926cc1a3460 0xcddddadcd0dddcdddda8dddd969adddd0d4d9d9ddd4dd 0x107346c9a82c08a7462b291364854c85a321b70c5035b968ab54c907291c183460 0xdaadd5ddadddd7d5ddd5dd6bdad86dd67dd8d97dd7ddd 0x847352c0ab9b0ca975239013a6854c85b62b8157a43809676a71c59b412c273410 0xdddddddc712c4d2ddd00dddd1d9d12006b1cdd14dddd2 0x6a78b1503c9b0c1489239043c6754c521829351ba70a59386b0ac24971ac273460 0x8ddd1dddd41ddbd2dd5dd28d8ddd52dd6d1d21a7d4dd2 0x1a75b690384b0c698523291347853c851b206a71b73459082b14c5ca0716239406 0xddd78d8dda6d0c69d69dd2ddddd8ad04dddd8d4dddd07 0x5a7812c03b4bac09872624c376859586b1260157a4b8a9375ab0c14931ac293468 0xdd3ddabcd1dd6d7cdddddd6ddddd1d3019dcd6d3d90d5 0x3a7b4c09182b0864172c20c97685958ba323a1546b38a9716071a54928ccb53b60 0xd15505dc44dd65cdd5d1adcdddda7c371dddd9dd7d15d 0x5a1346c9082b0ca486212413709c968b452051b76705893c9b12c52361aca73460 0xaabdd8774d67dddbdadddddddad8ddd584dd894dddd6d 0x1a7346c9b8289ca4072b291360754c85b32b81076736590b2c109549ab182a346c 0xab0cd5dd54ac0dd5ddd0dddd5add5dbdd80ddd4dd1dd5 0x196357cba82b0ca4762974c321059281ac6b5271a038b497691ac549b8a375c460 0x4ad8088dddddddddbd800dd00dd5d6ddd4dddddd6da2d 0x347056c9a82b0ca1862429137c854c56a13851b7a4b806972b7ac94931a5273460 0xab2ddd7d16ddddddd080d601dd56ddddddcddddd6adc 0x1458a67cb30c0374892b271306859c8b176a1204b230495b5b90c14c26a5a73a68 0xdbd3dddddad9dadddd4dd8ddc6addd7dd9ddcddda9dda 0x1a7346cb582b0ca985242913068c4cb39a285a076560b983a210c7492b1c138465 0x950dddd774d0d7d79dd35dddbdddd1d5d90dbd4dddddd 0x547306c9a81b0c398724201376859c8ba12a5147646b59a7120bc509234c348760 0xdabd8d8cdddc9d7bdddda2dddda81dadd8bcdddad9da5 0x9a7346b508c10c5a8627b403c9859c458a2b0716a83ab967107c254927acb13460 0xdd1d8d8d6d6d2d6d2d4d62dd55b8d2dd74d2ddddbdd2d 0x743b0a195c2b0ca95623961c02854c8ba720873a573549686b1435492ac0183c60 0x68dd3dddadaddd81dd85dbd89d98c1dd7dddcd4d1dddd 0x8a735421963829cb145296154700791b61a683b5b2058a4368247a07989375b21 0xccc4ccbdbcdcc35cb7cddcd4cda6dcac4cdccdc7dd0cc 0x369240b5a8cb0ca184272913c80a4c8761b65183a23059879b74c5a6012c293496 0x7ddd0ddcd4dd7ddbdadd6d0d1d65ddd57ddbd9dd7d4cd 0x5ba713924837586b4922ca806b90194386312478b9053422a057487a651b57361 0xcdd944dd771d6cccc1ccc6dd9ddbdcc1cccccccacdd0d 0x1740563ba82b0ca586292413c085968b512b51368908bc377204c14926ac793460 0x7aa3dddd6d6cd4d3dddddddddaddd4adacd3bd4d7d3dd 0x3a74b6c9082b0ca97625201395849c561b3852a7620896571b7ca4432b8ca73460 0xdddddddd716c5d5d1a0d0bd5dd8dd10d0ddd9d9dd4c9d 0x147c5609a82b05a968232013c785948bac24713ba73cb968521ac04928a06b3467 0xda3d848d0d3d9d6bd4d6dd6ddd4780ddddd0ddddd9ad6 0x573b4ac908290cb487232013584c4c8a156132a7920579a86b90c54b271ca3086b 0xbddaad8dd1ad63dd9bda761dd618d6d584ddd34daddda 0x1b734650a8240ca9862b2017c9859c8b532a61b7530859b72b04c14913a72a3460 0x3add8d87dd6c9cd7dadd54ddddd8cda6d9dddadddd5dd 0x1ba854c967240ca98623921307856c87519b405a323806b76a70c51b259c4234a8 0xd6d5dd7cad3cbd4addd75ddd0dbdd1dd7d0c9d9dd6ddd 0x1473b6c0a82b0ca96524201376859c813b2b8a5164580937a2107549203c7b146c 0x4a57d5d4dddc9dddda8d5dddddc8ddd7addddadd79ddd 0x675841c0ba2b0c598a24401326859c8b16645b73a738a2b0620bc54901ac973518 0xddd7da33d93cdddd5dddad1dddddd1d2dd1c9dddd1dd9 0x1a7843096c2b0ca987542910c6851c845b2b5a70673809b6642ac5b129ac103498 0xdadd75d4d43ddd375a9dd435d2ddddddddddddd275d7d 0x3a942516781836b9a42248967ab017349b5261a73a205c71084a6b70843895b23 0xcccccbcccdc5cdcccd7dcbcccd5cc85ccdcc15ccc5c0c 0x1a730589bc2b05a4c726271906859c8b3a2b4a08673569b46012c32915ac481470 0x3ddddcc87dad6dd7dd8d3dd4dddcd1d4dddd49dd7ddd4 0x143076c9a8b70ca4862b62c30a854185bc8b3196a26059b39710c52b17a345c462 0x2d0995dd54d49dd59dd5d7ddddd3ddbd17dd89ddd931d 0x5a70b4c631280ca973242413057c9c68152a3b8767580936b210c5492a1ca904ab 0xdd8ddd1ddbdd6d487a6d1dddddddb1dd598dd4ddd9ddd 0x3476b950a82b0c8479262710c6859cab1343081ba53209676b718c4921aca53460 0xda12dddc719cdcdd18ad1dd5dddddd3d7d18dd17a9dca 0x1a3749b068260ca48b278013c7b54c521a6239815b5809377a10c84960a52634cb 0xadddb5dcd49cdc5bdd5dbddbdad3cd2d94ddc94dd9dc2 0x5a73b0c9182b6c198724964378c54c8b235b0187a230a9875a76c14921abc63460 0x61d2ddddd40ddd0dd1d6dddd9d90d6d01b6dd14dddd25 0x19a806c5372b079a862c243760859c85b123b10654185b6729b0c54930ac2a3468 0x4ddda9dcaddcda6dbdd56ddcdd377add1bd779a3daddd 0x1a6345c9b82b0ca93526241306859c8ba320815b675b09386214ac4917ac783460 0xaddddddcddd0945ddd8d5d0ddad8dddddddc764d79dd7 0x3a704659182b06a9752c2913c6854c8b1a2b8a315530b9670274c14921ac783460 0xd0dddd1d4acdcdb9d9d1dbdddd6dddcd8ddbd4ddd3d7 0x34b761a298157cb3482294a67b5019b8c24a56180893a56235817097451b62743 0x3dd6d5ddddccc7dddd93dbcc5cdaddcccddddadd448dd 0x1a792bc5846b5ca987234013269c1c069b56327ab4b069375a12c84079ac183a50 0x8847d4ddd3d52ddda06ddd3dd68d5dddddd5dddddd76 0x8a795bc0342b0ca956135063792c4c821bb18a5764380217627ac04910ac573469 0xda3d24d306dddddd1a92d91ddddddd18ddd102ddddd1d 0x7a6491c0b821c3a9852b2cb30985018ba32b56a7843806576270c54921ac1b3469 0x4ddddaddcd3dd9dddc9dd915dd9d6cdd9ddcd60dd6ddd 0x5476b0c9382b0c4986212013958c4c8b152a589b3730a9686b14c54071aca73470 0x6dddddd1d1dddddd1d9d6dadddadd1adddddadd7add7a 0x5a74b6c1982b0ca98623201379849c8ba58b53a764650937027ac54129acb78b60 0xd42ddd7dd6cdddd1d1d0ddd3d1dd1d50ddc1d13d1ddd 0x3a7846c05b2c01a48b262013b6844ca69369527cb238097b0718c54921ac1a3460 0xa5d77dddd1ddddd795d89d9dda95dd35d9bd19d759d75 0x7a5046c93b2b0ca98523291367054987a1b15687a2305c68b47ac52901ac831469 0xda828dd3d1dcdd8cdd0ddd0ddd1d6d3dd4ddbdd4dcd48 0x5a0346c9182b3c9407212413706c6c18a52a5187983506b72b79c549a61c238430 0xdad8883ddad79d0d99d8addbdda0ddd50ddbd6dadd9dd 0x43b80ac9672bac598726241c76859c80512051ab6438b9a76b73514921aca30048 0x3ddda57cd0ad9ddb5dd07dd51d0d7d07d0dcd63dd9cda 0x1a7496c0382b0c5864232013867598c35a2a518764ba06372b19507910ac29346c 0x4d3dd5b709dcdd6d5dd6ddd5dcaddd3ddddd8d9ddd9dd 0x1a38b7650c2b7ca486532413c9859c8014205b3766309857921bc54217aca83b60 0xa0dddddd7d769bdd5dd07dddd20dd10ddddddddddddd9 0x1a538609bc2b0c397624291360854c8a132b8a57045ba9672701c549b31c253468 0xddd5dc7d7daddddd9d8add6dddd861d6dddcddaddddd0 0x1a7342c908b36c54879a241906859c85042ab5160738a9606b30c54729a2c31567 0xdddc856ddddc6dd5dddd0ddd52d87ddbdddddb02abddc 0x641750c9a82b0ca94521201376859c85a32ab156873809b46b12c529a18c473460 0x4adddd7cdd3c9ddddd840ddbddd4dda00ddcddddd9dad 0x1a780625349b0c698723291306854c8b912a5107b438a9571b70c549c6ac230468 0xdd3ddad37dddacd7ddddad6dd6a5dd3d6ddcddddaddcd 0x9c734610a8210ca48b36207396859c86a12b5147a1b50968297ac04c0372c73564 0xdadd4587d4ddd45ddd4dd365d2d8ddbd6ddd8dddbdadd 0x387659c0124a0cb4795624c706359a845b23b187a13809676a20b529158c47346c 0xd1d8d8dd5d9dbadcdd8dd5db02cd14db1dddddd1d9d1d 0x5c912ba638374265cb926c048970b381aa1273588954637a97b45310760264521 0xdddbd7ddd1d4adccdd651ddb7a1dca1dbdddddddccbdd 0x1a7b5049362b0ca9865420137c954b89512a618794380c671b72c52c05a4a73a68 0xdd3586d75dd4cd8ddadd65dbd2dddd360c6d9d9dddddd 0x91b846c0532b0ca587212a7304859c851724763b5b3809612910c7b941ac2a3468 0x1dd3ddd1d76cd4addaddddd70d4d6da06ddcddd4d9dd5 0x5a7841b9632703694a812913c6054c851b2a0c176730a98b6b42c52981a54387c0 0x80dddadd54dbdcd79c0dadd0c2ddcddddddddd2da5d84 0x9a0b46c5382b10a48623241390859c857a2a61c7503859672b71c54107a92ac064 0xdd3c8db7716cd4dd7d457bdb1dd8dd36dd1cdddd3dddd 0x61754ac3b92b03978c2426c30a854a856cb92107a03256876b12c549b1a7859460 0xd80d89dd74d0dd8739d50ddcddd8cc9dddad8d4ddddda 0x1a346059b82b0c53a82790317485718b2a293a1b648709ac6b72c509421c653460 0xdddd8c8c56a7d6dcddddddd5d59c82dddddcd9d46d2c6 0x5a7806c9b4240c69872b201376859c8b132b35176458a9b72071c54961ac2a3068 0xab11dd4c013c9d6d16d01dd3dda3ddb0d01cdd1db9ddd 0x3978b016a4280ca4279bba13c2754c15a62b793067305986682ac54b89ac153417 0xddddd4dc5d0c6cd5dd12ddd1ddddd1ddd4ddddd21ddc2 0x1a7860c59b2b0ca98624694312054c85912b0136a13079586a47c54a2b9c873860 0x8d33dadc543cddd7dad5dddd5dd7ddd7dbdcba7ddd7d8 0xa670415938270c69152b241308b59c8ab12b71836730a9b86204c54928cca73460 0xdbd8dcd35ddd94ddbd8dddb5dddd5daddddddd4bd5dda 0x1a780659bc270c9485ab291306854c8ba66b103757382a4ba210c574269c4b3908 0xab33dcdd9d3ddddd99ddddddd6dcddbddddc49d2d1dd4 0x1a70b52368c70c34862b24836b059cab512b51873610a9540972c14937aca824b6 0x4d6ddd0cddddd7dd7da85dddddd56dd6198dd9dda9dcd 0x13a546c0b82b9c648725281a740c4c8b612901376058a9b71b72c52963aca93460 0x5db38d7dd367dddd0ddd7d9d5dd0dd9dd4dddd4d59d64 0x6a734c01b8290ca48b232413c6051c8b9a209a5b895036b76271a54127ac75846c 0xdb55d8ddbddddddd9dddddd33ddddddd68d0dd137ddd7 0x1a7845093c290c5a832b2314c6854c96812b51069830a9b71270c34927ac7a5468 0xaddd0a66ddd06d56d5a6ddbdddadddbdd4ddddab7d4d7 0x1a7049c5b82b0c5a86232413690c9c83a12b518a66b0a9870274c54927ac738460 0xdd3d88d3dd3654d3ddddd3dddddddd35dddd594d7ddd7 0x1a7046c5382b0ca486539213706445823ab951873238096c0a7bc5491bac279410 0xaddd88dcdddc57dcddd2db6dda9d6dd5d9bc59dd2dddd 0x1a7806c93b2b0c7986252410678c948b16235b17ab38596c1274c54907aca30048 0x43dddddddaad54dc54ddd065dd3d6d36dd4ddd4da9ddd 0x4a70b1c5382b0ca986732963704c4c839a2b5167a40851396a02c74291acb73b80 0x9d3d9883d61d57dd9d5dddddd2d81d351dd9512dd15dd 0x1a7b460938240ca9872b2083c6159c1b5a2a51673b3051962804c549671c2a3470 0xbdb6d58c7ddc946d5ddd54d5bdd5d8dddddd9d96bddcd 0x123476c958a45ca9860390635b717c8b062ba1856135b9807240a549201ca7332b 0xddd88d3dddcbddb0ddbd4bd92cddd3ad70c8dd2ddcda 0x597341c0b62b0ca47623a4130c859c8b212a81576b580937697c254921aab73468 0xd8bcd6dd7ddddd8ddd8d6da80dd812d0d6dd0ad3ddd05 0x96534ac0b82b0ca48623201379859c8b762b6157a9580b360271c54921acab3410 0xddd58d77d4a7ddad5addd4d31d481ddddd1cdd13dddda 0x1a73b6c5082b0ca987245413728c9c8b1320561ba4305798ab72c149126c983640 0x40dd8d8ddd6daddddad0ddddddd86d076ddd9d5ddddd9 0x107346c9b82b0c54372929a376854c8b13b15a0769681237027ac54918a5cb3460 0xddd2dddddddddd6dd0dd0dd5adddaddddd6dddddddddd 0x17534609ac290c64852b201ac6b54c8b162b6781a93058b71203c54925aca83410 0x3b3dd7dd54d7dd8d9a77ddbd9ddd5dddd4dd9dd7ad3dd 0x147306c9a82b08a736242c106a854c89512b0197a487b963123a9c452ba0b38460 0x3dd99d3d7ddd9d675ad355bdd5dd6dd6cd6db9d3c5d6d 0x147306c9a82b08a736242c106a854c89512b0197a487b963123a9c452ba0b38460 0x3dd9dd3ddddddd67dad96dbdd55dddddcdddbdd36556d 0x147306c9a82b08a736242c106a854c89512b0197a487b963123a9c452ba0b38460 0xddd9dddddddd9ddddadddd5dddddddd6dddcddd36dddd 0x1a7536c0b82b0ca45623206397854c8b312a6137870894b1120bc9472a85a9c460 0xdabddd97dddcdd6dda8d655dddddddd9146cddd36459d 0x1a7856c90b295c047823b01364854c98a62ab637983ba9672570c10945ac173458 0xdd3ddddcdd3cdddddddda5dddddd6dddddb4dddddddd2 0xb43801795a230c498a21291ac685bc8517271304ab35a96762c0354920abc70468 0xdd5dddd6dddddcddddd5dddd8ddddd7dddddcddddddd6 0x1a7b05c9382b0c598623941327853c8b1a625017aa38b9276b04c14917ac235460 0xdddddd8ddddda4ddd5dddddd9d9dd6dd0d4cdddd6dddd 0x47b98a136529863457113b5786a05463c715249603a82412697ab9108c04c7ba3 0xddddddb8dddddddadddbbcda2ccddccdd28ddddb5b508 0x197346c0b82c06a4852ba41376859c8b132b0a17853809b7297ac14916ac23b460 0xdb5ddddddddd0465dddd5dd5a6ddd2b0dd6cdddddddd2 0x647052b9a8cb0ca98524971306854c85a36a321b842809376b7c15497cac173460 0xdddddddddd2ddddddddd05d39ddd5ddddd2d1ad7ddcd6 0x1a5b46c938290c5786242413678c3c8b1a295a076a30b9872b10c54917ac23846b 0xdd0ddd8dddd074dddd7ddddddddda1d5dd6ddd4dddd65 0x107346c9a82c08a7462b291364854c85a321b70c5035b968ab54c907291c183460 0xdaadddddddddddd59ddddd6ddad8dddb7d68dddd6dddd 0x1a38b7c9042b0c34865a246370859c85ab2b0537a1a879546290c542391c173468 0xdddd1d6dddadddd5dd4ddddd52dddddddddcdddd69ddd 0x847352c0ab9b0ca975239013a6854c85b62b8157a43809676a71c59b412c273410 0xdd3ddddddddcdd2ddadddddddd9d1200dd1dddd4dddd2 0x1a75b690384b0c698523291347853c851b206a71b73459082b14c5ca0716239406 0xdcdd9c8cdddd0d6ddd9dd2ddddd8ad04ddddddddddd07 0x347056c9a82b0ca1862429137c854c56a13851b7a4b806972b7ac94931a5273460 0xdad2ddd7d16dddddddddddd0dddd6ddddddd9dddd6ddd 0x1458a67cb30c0374892b271306859c8b176a1204b230495b5b90c14c26a5a73a68 0xdbd3dddd5dd9dddddd4dd8dd26dddddddd62ddddaddd6 0x3a704cb9652701a4852b241308bc9c81b32b5c87673659b0621a054927a70a34c8 0xd6dddddddddd84dddddddddddaddddd5dddd1d4dd1dcd 0x743b0a195c2b0ca95623961c02854c8ba720873a573549686b1435492ac0183c60 0xd8bdddbdddadddd1ddddddd1ddddc1ddddddcd4d6dddd 0x8a735421963829cb145296154700791b61a683b5b2058a4368247a07989375b21 0xddddddbdddddddd4bdcddddddddddddcddddddd7dddd4 0x369240b5a8cb0ca184272913c80a4c8761b65183a23059879b74c5a6012c293496 0xddddddddd1dddddddddddddddd6dddd5dddd5dddddddd 0x5ba713924837586b4922ca806b90194386312478b9053422a057487a651b57361 0xddddddddddddddddddddd6ddddddddd1dddddddadddd6 0x147c5609a82b05a968232013c785948bac24713ba73cb968521ac04928a06b3467 0xdad5dd8ddddddddbdddddd6dddddd0dddddddddddddd6 0x1a7308c95b2b5ca38627914067854c1b0a2a5b086618b9372574c94937ac2a3460 0xddd0ddddddddddddd5dddddd9ddddddddddddddd6dddd 0x573b4ac908290cb487232013584c4c8a156132a7920579a86b90c54b271ca3086b 0xbddddddddd7dddddddddddddd6dddddd8ddd6d4dd1ddd 0x1a75b0c2689b0ca58927291306854c915b627a13873849526ba4c8492ba0173350 0xdddcddddddddddddddd8db0dddddddd0dddcda4ddddd6 0x19a806c5372b079a862c243760859c85b123b10654185b6729b0c54930ac2a3468 0xddd7ddddddddddddddd5dddbdddddddd1dddddddddddd 0x3a7846c05b2c01a48b262013b6844ca69369527cb238097b0718c54921ac1a3460 0xdadddddddddddddddddddddddd9dddd5dddd1dddddddd 0x56734ac0182b0ca18623a013729c4c8295295187b038b9676b72c54ab19ca73460 0xd93dddddddddddddddddddaddaddddd0dddddddd6d4dd 0x61754ac3b92b03978c2426c30a854a856cb92107a03256876b12c549b1a7859460 0xdddd8dddddddddddd9dddddcdddd1ddddddd3dddddddd 0x597341c0b62b0ca47623a4130c859c8b212a81576b580937697c254921aab73468 0xddddddddddddd4ddddddddd3dddd1ddddddd0dddddd2d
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
def ops : List Action := [⟨3582863420437008,#[0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22, 24, 27, 25, 26, 28, 31, 29, 30, 32, 35, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 27, 29, 28, 30, 31, 33, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 45 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 524) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1044, 1060, 1092, 1156, 1284, 1288, 1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [1044, 1060, 1092, 1156, 1284, 1288, 1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 524) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P524
