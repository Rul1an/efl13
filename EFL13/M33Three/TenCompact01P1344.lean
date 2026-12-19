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
namespace EFL13M33Three.TenCompact01P1344
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 770, 1344, 3073, 6146]
def xs : Array Nat := #[28, 44, 52, 1036, 1044, 1060, 2060, 2068, 2084, 4108, 4116, 4132, 1048, 1064, 1072, 2072, 2088, 2096, 4120, 4136, 4144, 5128, 5136, 5152, 2116, 4164, 1156, 2180, 4228, 2308, 4356, 1540, 2564, 4612, 5124, 56, 2624, 4672, 2432, 4480, 1664, 2688, 4736, 5248, 5632]
tenPlans 0x1600a404a015006808c02602480a4001c5012408a0430244112090844421212088844a105042811030814406106082840c10c0850418812405201882440a203084841420600d005801c 0x300540090044021010408104042011004800b00540090044021010408104042010c0054024010808204082021008604280120088042020810208043001200880420208101060828012008804202080c00500240110084030014009004402100c00500240110060028012007 0x10b94675a8270689342b431c685bc581a72308754bc29376420a50b695c1389460 0xddb5dda69bdddddddbddbcdadacddcdddddd3bdcd9ddc 0x1c36b054982704a9862b4219085ac681a52950b7a3439078b7ac52467ac1353b60 0xdcbd6d5ddcddb4847dddccddddd8dcdd8d49dd39ddd41 0x1075a632b8c704c9852b421c689bc581a36b86ba73429630b07c549570c1380452 0x4a7d5ddd9d9d64d4a3ddaddd49ddddddddddadd5dd4d1 0x1937560ba8270ca9862b421c085b9c81562b86ab43429376b70c54537ac1389410 0x4dc0d5ddddddda44dbd6d9da4dc452ddddda36ddddd9d 0x9450bc71a82706a835cb9a1c6b08c826a73b58b4930293c6b796540a15823c1264 0x44d41ddd20d3ddddddd6dd6dddd4d5ddd7ddd21d05ddd 0x9ab406c718273ca185244912685b28a01765560b734793b6b20c54531aca389460 0xd0ddc5addd5d6ddddb1d1cdad5ddddddc3d1dd22ddd9a 0x19c4076ba8570ca8362b431c085ba8615723587b61429376b20c545a79c1389460 0x9dcdd05dddd2b44ddbddd6dadda45d0ddddd3d9add4d1 0x1a7b48c0539409a5762c9310b758c8415a2608764a259376ba06749a23c138b410 0xddd8dbddddd2d9d9dcd8c6ddddd6d2ddcdddddbdddd9d 0x1835692407a3625a7b90ac20549704719258937b140b1738523466a8498a3c6512 0xbdc4addbddbbcbddccdb4ddddc0dc80ddcdc80cddddcd 0x1549260ba8c975ca802b21bc68a7c891536b06ab734a9756b70c845327c1389460 0xddddd2ddadd4627d2dddd0ddddd4d2ddd3dd3d2ddd491 0x1054763ba82746b90523921c685ac8a1072b08a5734293a6b70c54967ac138b460 0x9d58ddb6addd494dda589cbdd9c5dc4dddddddd5db491 0x1098c63ba45905ab8c23421c685bc281576b06a47345938670ca94092a1238b560 0xd72adddddddd6d77cd1ddd7abdd4dddddd2ddcdcddd91 0x1a64073b582705c986ab961c085bc381a72b827ba3459276a50c249670c1383469 0x9ad3d0dddddd244d0bdcbcddb9c4dd4dddddbd3d0d4d1 0x3a12980456715a4627b89b5760380378a2b66531780b27a131a54961a480b54932 0xccc4cccccccbcdcc98ccccccccc9ccccccccc0cccc9cc 0x1a34b60958270ca9852b421c685b7c89a12b860ba3452376b70c54732ac1389460 0xddc0ddd6dddd644d7ddcd09ad7c4dddddddd3bdd691dd 0x1a90b67258c704a9862b421c085bc281576386ab95409376b70c54932ac138a460 0x4dbaddddddddb6d4dd5dcddd45dddcd9d32d3b25dd4d1 0x381297405a61562b97a84c6b305a0b8a923731a47808574131964260758b641b32 0xddbc6ddddcdccddd94dadbddccccccdddcbc0ccdddccc 0x1a2643b90583c4a926b78b104596065314b79821350532871a74879a46805b63a2 0xacdcdcad5ccdc9cdc81cddcc7ccdd8ccccccd0dcccccc 0x1a4bc973582704a6259b5cb168049386a72b8570634901760b2a54b38ac128436c 0xddc35d8d8c0dd56dddd9dd6addddd9ddddd5359d9dddd 0x1a7906c2b857345c8a2b42106859cb81506986b50342937ab0a954937a7c381462 0x4dddbdd7ddad64d0dddd9cdb4cdd9dddd3dddad5cd4dc 0x4930567ba8270ca9861b621c0b589c8257ab86a543402376b70c54931581392c60 0xd9cd1dddd49dd6dbdbdc9cdadadddd4ddd1d362dddd9d 0x17950a3cb82937a6042b4218b056c681572b8604314c9372b71c52547aa1389860 0x4d0ad58a8ddddadbdb5acdcdddcd5ddda46dddddddd9a 0x1a8247b6035326b947a89c104576034a56b153b1470892676135827159803a94b2 0x9accdd57dcacc7ddccdd5bddccccccdddcc9c0adddccc 0x1a34b760c8970ca9852b921c685b68a1c72b0975a342937cb80c54a375b1329460 0xdd5ddbddda52454bd65d6d0d0dd4dd4dd6dd3ddd6d4d1 0x1a5947c3b86407c6a52b9b106758c8417a2b06a5435b9376820c949372c1b86410 0xdad8d0dd6da2d99ddddddcddddd59d0dcdd83dd5ddd9d 0x1978b650a3250c79382b4281cb6a9c8a632b06b54742a156b70c54c07991237468 0x79cddddddd9ddd343ddc9dcd4cd4d8dddddaddd0d7dd9 0x1a34892705c3487b52a6921045780567a1b89b371a03b2468143796a41805693b2 0xdadccd96ccdbcbd88ccdcdddd6d9cccccdddc09ccccc8 0x1034c652b8970ca4263b613cb85a9581a72b8605a3294176b7ac58047ac1359460 0xd0c5dd838dd3d6ab7b36dddddd283dddddddd694dddd9 0x1ba90635c82704a98b23421c68a9c7819b258605734523b6b70c54792aa1386410 0x407dd9aadddd3474ddddcd5d47cdddcddd5ddd6ddd49d 0x1734b6c0a8596ca78b244210685b9c81572b8675a3429376ba0c54937ac138b460 0xdddacb0dddd26ddddd56dcdad9ddd2ddcddd3dd56dd91 0x193bc675a8070ca9568b421cab089581b76c860543409376b70ca4932ac1382465 0x4d2a5baddd9dd644dadd9d5d4dd48dddd8da3d2dadd92 0x372198045a61578496abbc58094a049631873b249802a617ab2611735487950b32 0xbdccbddddcda5dadcb5dddddccccccdddcc5cc0dddccc 0x1359b6c2a80705a9362b4a195b68c281a73b86b043459376271c54807ac1389462 0x4dd0dd868dd5d6457addbcdd4dd48cdbcddabddd5d0dd 0x134b56c0a82704a936859210a64ba831c72b085c734293b6b70c54567ab1389410 0x955dddd6dd3d5d7ddaddccdddddddbd5ddd93dddadd9d 0x1094b235a8c70ca6832b491cab58a581673b860573479326b71a54902ac1b86409 0xd0d5dbc20dddd44bdddddddd5dd492ddddd6ddd5d64dc 0x103946c2a87403a5872b9217685b4c81572b560bac92b376ba047943a5c1389560 0x30d0d5d6d45d6d8d8dd6d0daddd9dcdddcdddd936ddd1 0x1739260548c45ca9867b921cb856a681702b860b7375934bba5c44937ac138a260 0x3dddddc3dddd299dddd69dbdddd2ddddddda36d3dad91 0x1a390642b85704a986256210b845c981572b86057345c3b6b70ca9c37a4138a960 0xadda9dadddddd67ddbd6cdad2cddcd9cdddd36dddd9da 0x1b7409c5a2690ca68725471068ac9c81a56b560b834b93762b0ca4735ac1389410 0xdddddda8ddb2d44d2ddd5d58ddd4d2dd632d3ddddd49d 0x3a74b6c019570ac9815b92106b58c3815a2b76b803459286b70c54972ac3a84761 0xdad0dda6dda22d9a8dd6dcddddd4dd4dcddddd4d643d3 0xb3795a60182904a78623681c574ac891ba25b07563c29376320b54b57ac1389460 0x3d40dda4dd4d34ddda4adc0d4dcd8cdbddd851dcddd9c 0x1a7059cb682934a6802b42106758c081a92b865b7349236bb70c54537ac138a410 0x4d5dddad6dddd4d7ddd9ccbd4ddd5cddc3d8dddddd4dd 0x193b0a4758270ac6842b421c6b58cb81a729865043459376b01c52937ac138a460 0xd0ddddad6d96d5dddddc6c6dddcd9dddbdd83bdd6ad9d 0x1a362bc9587903a6852b421b6857c91627ab807b414503767a0c54132ac1389460 0x4dddddadddd8d5442bd8ccda4dd4dcbdcddddb2d6dd9d 0x165897b2a3c3475a28069b150487036712a82936140ab7463419868041975a53b2 0xdddcc8cddcddbddd4c8d9d04dddcc9ccc0ddccccccccc 0x1034569ba8270ca9852b4a2c61589b81a72c860b73409367b70c54532ac1389460 0xdd5db5c6ddddd44ddadcd9bdddc482ddddda3dddd94dd 0x1b940537a82965ca032b0714685ac381572b86b193459b76b2369c9a78018ac460 0xdddd3d8d8ddd4d4dd7d6d36dcddd2d4dd3dcd4d4d5ddd 0x4a79b603182901a85b26421c6758c891a52b560843429376b50c14937ac128ab60 0xdbd0d5a6d45d6d9db7dcc0ddddcddcdd78dd3bddddd9d 0x1a384650bc2907a4832b41bc6850c581a72b06b543c29176b70a54307ac1259468 0xdd35d8a6ddd36ddd7d76dddaddd8dcdd8dd9d3dd6dd9d 0x1c395640b82706a9542b4210685ac8a1572bb8a5434c9376b70c52967ac138a469 0xddd8ddda9dd30ddd7dd8cddbddbddcd9dd0a3bd0dddd1 0x1a08c653b92937a58b26428c6150c581a72bb60543409376b70c94937a812ca468 0x4ddddda6ddd96d447d7dcddb4dd42ddcdddbdbdd5dddd 0x1a3076c8b5270ac9862b4215086bc681a72986957340b39ab70c52937ac135a460 0x4dd5ddddddd5b4445d9ddcdd49d4ddd9c48d34ddd84d1 0x173b6a20849327485ba6692054a80a4879153a4281098157b237617346693a05b2 0xccccb6cccccccbb65cbccc5cccccccccccccc90cccccc 0x16c4095238790ca63b244a1c8b579287a63bb8076346957cb70c54192ac135a480 0xd0dd1bdd8dddd5dd87dddd6bdddddddddd2adb2ddbd9d 0x4a3726cb58970ca9832b4210689b9c81a72b068b43459376b70c54937ac125a160 0xd1ddc0a6d4dd65d58bd6dcd5dddd2d0dcd15d1dd6dddd 0x17b2a30985432954ba68ac15409603876149ba1375092468159a782346703bb5a2 0xb7c5dddbdcd5cdd76c1dddddccccc7dddcccc0cddbccc 0x7a4b063c582035a9842b931c746ba581672b86019c429376b20c15904ab138a865 0x910c5bdddd843d9ddbddcda5d9cddd5cd31dd1ddd4dda 0x1739b6045825a409368b9a12cb48c856072b58b2374ca376b20c77195a9138a460 0xdddd19dddddd24ddd7d8cdcd4d57ddddcdd5d6d4ddddd 0x3a12785409618765ba2439b0247c0ab259674a163801935837a146789480b3b152 0xdbccd2cbccdc4dccccdccdddccccccdd8ccbc0c8ddccc 0x1a47b96538295ca6872b210c6b589180a73b8a0563739c26b2045491751c38a460 0xd045dbdc6ddd3d7bdd594cddddd48dddbdc8d7ddddd9d 0x9054c6ab783703ab8526491c685bc283a19b8605ba4b9376270c549015c138a462 0xd150ddd6dddd6443dd5dcaddd7b4dcdddd1dd1ddda4dd 0x1a94b6c0382705a93b2441c9685bc381572b08ab63429176b70c24507ac138a469 0xaddadd568d5dddd67d5dcd0dd5dddc69ddd33bd0ddddd 0x1a3546c0982409a76825921568cbc841a72b081b63c29376b51a84037acb374a60 0xddddd4a60ddd59d9751ddd0dd9ddd2d0ddb93b5dddddd 0x1a304695b82405a7862b921c085bc581a72b847a9390b376b40a52637a9138c410 0xdd4dddd6ddddd6d97d76dcdd5d5dd9c6dddc36c5d5d6c 0x1a4906c3b82704c9362b9216084bca81573b80a57347b326b70c54958ac128a469 0xd5da998689dd0d7b0dd6dcdddddd2dddc5dd56a50ddd1 0x16784a09235325796a848c154097035b69a1b92314025a68314868174a703bb562 0xdd4cdbbddcdc4dd5cc9dddddccccccdddccbc0b5dbccc 0x1a7856c0b32b0c798a2692106857ac81b325b65143429086b7ac54579ac1389460 0x9addcd76ddad6d443ddddcdd4dd4524dc3dbdaddddd7d 0x1a79b65c382730a9865b421c085bc086512b81ab43429c76b70ca4907a2138a469 0x4d0adddd9ddd2d44dd56cd0d43d4d2d9d0d3d6ddddddd 0x3a12760459819b6752a88c5b30490453b2763914570298a11a934876a460751b32 0xa7c4ddbddcdcc7dbbcdbdbddccccccd7dcccc0cbddccc 0x1a345962b87907a65b23421c685bc8a1576bb80593429376b70c54907ac138a412 0xd0d8dda9ddddd44ddd78ccadd6c4dcdd60db3bd0dd4da 0x1a64b950782709568a2b921c6854c7845a3b06b5734a932637bc5210b9c138906a 0xdbdd1dddddd3338d8ddcccddd7cdd4ddddddd44d6ddd4 0x1470b632a8970ca9852b951ca8602681354b869173450327270cb4b09ac1689465 0xddc69dcddbdd4dddda2cdc2dddc4ddddd3dadbddadddd 0x50c4b631a82740c9832bab1968542786013b8c5963409326270ca457babac84761 0xcd7dadad9d09d5d6dd2d99dd1dddd2ddd7dddad9ddddd 0x1a78b6c054270ca9832b92146b50ac81562353407b029368b7ac5a9076c1288419 0x9d74cd5d4da4bddd46d4dcddd9ddddddbdddd3d5d8add 0x95704a2168b70ca4863b921c04a8a3168b2489b543952c76b78c54107aa53c9021 0x5d30d0dd1ddd2ddddbdcdcd6dddd1dddd3d6d53ddddd9 0x193506b7a8270ca9852b4a10685b9c81a72b8706434593762b0c5496cac3281450 0x4dcdcdd6dd9dd54bdbdc9ddd4bc4ddddcdda63bddd391 0x39217a5406816548a9274c507b8a0931a857842ab602b63161547879b330651942 0xddccd7dbbc6ccdb7ccdadddbccccccdddccca0cdddccc 0x1039b645c82908a5672b471c68abc891a72b5b064342c360820ca9507ab1389415 0xddddd9a65da3ddd47dddcd5d4dddddd5dddd37dddaddd 0x193c560ba82709ca862b421c085a6891a72b0451a34a9b72b70c523675c1389460 0x4d3cddddddd3d5db73ddd9bddddd3ddddd4dd4d6d5d3d 0x19640ac5b8275ca9468b41cb0a589281a73b80b523459176670c52397ac1384260 0xdd022dadddd63dd27adabdd9d3d23d2dd8ddd6dddad94 0x1723460a9853c697b2a4ab2504960854b73159721a0a3167293a816738854605b2 0xddd9dd565cddc9ddbddddccccccdd8ccccccb50cccccc 0x1a7946c038270ca4862b9150bc46ac81542b052763961b72270c54937aa9381860 0xd5d3d4d6ddadd2db8a5dbdbdcddd9dbdcdd5395ddddda 0x147506cb38270ca9862bcb60185a81a3256b290643459b7c270c54a176ca389410 0x4dddddaa9dddddd483d8ddddbad4dddddda9bd2d59ddd 0x8a1b4563792409a65c2b5217b8c0c983642b08a563c2537697b4a4c01a0128a965 0xadda90dd0dcdddddd7ddd6dddc0dddbdd09db1ddd8dd1 0x1c39760b582756a9842b401368a9ac81072b857b43423096b2ac5a967cc1853460 0x4ddcddd699ad5d4d7b5dcdb5add4dcddddd5dd3ddddd1 0x195406cb78270ca9856b4210685ca782c16b860573459326b70c54937a21384bc0 0x9dddddcd9d9ddddbdbda9dbadda4d2dda3aa3d4daa19a 0x1039465ba8270a54362b41bca896c891572b087b43c2937ab20a54967ac1385460 0xddd8dd569dd3dddd7dd8d50dddcd9cdddddd3ddcd5ddc 0x197b06c5a82704c9863b4210cb68c586912b89075342b976b7c054537a8a314269 0x4d355dadaddd2dd5dc1ddd5a4ddd5dd0dcd4daddadddd 0x1b3876c0a9290c5a862b61a0784c9c81572b05ab63429386b20c54937ac1385460 0xdbdda7ddad4dd4d77ba97dbd4dd4ddddddd53bddd5dd1 0x1a79b3c548240ca5962b921b083c5c843a6b8670437523960abc48172ac1b95760 0x7dd01bad8da6dddbdadddd0ddd489ddddddd7d23d5ddd 0x371269054a8187265ba96ca20854045923b758a136038971b7218176a464930b52 0xdbc4abdddcda8bddccdaddddccccccdddcccc40dd8ccc 0x1765c90ba82907a6432b420c61a8c581a72b860b43429376b70c58937ac1255460 0x4dd55d8988d6dd4ddbd9cdbdddd4dcddd3d8dd5d65d9d 0x3821a9504761a96572849c70b654046153875672a8021b39431b88a9b396a40752 0xdaccddddacdccd14ccdbbdbdccccccdadccccc0dddccc 0x1a3046c9b8240ca9862761c07859a841572b96b5437503b6b20c54937ac138a460 0xddddcddd9d5dd687dbb89d7bdddd2ddddd9d36ddddd9a 0x1a3906cb58298ab7502c41c07658c591a76b865b43429376b20a54837ac1389410 0x4a0dd0ad8ddd6d447bd8cd7a4dd4dddd6dbd3d2dddd9d 0x1479c63ba82704a9862bb10c5968c821a359b605a3459136b78c54027ac1287460 0x407dddd60d455694d3ddcd5a30bddcd9ddddddbdd94dd 0x1a3406cb58270c69832b42b0615cac81572b859b6342a379b70c54936ac128a460 0x9dd6d0d69d89d44d7d5d9dddd9d48d09ddd8ddaddd49d 0x103946cba8270ac9845b421568cac581a76b860b43039276b74a52904ac1383069 0xdd5dddaddddd6d5d7bddd5bdddd2d559dd5ddd35dd2d1 0x143bc650982704a9852ba21c6b58c581472b06a593439876b7ac52049ac1383460 0xaddddbd60ddd6a8d7ad6cd09dddddcd0bddddb3d6ddd1 0x7946c135ba0c048629131306a58b95ac32b8180c7a972346b70c54a01581cb9462 0x4dd5ddb46d8dbd65ad4d69dddd89ad6ddd5dddd6d5d9d 0x10b94675a8270689342b431c685bc581a72308754bc29376420a50b695c1389460 0xddddddd6dbddd2dddbdddddadddddddddddddddcdddd1 0x1c36b054982704a9862b4219085ac681a52950b7a3439078b7ac52467ac1353b60 0x3bbd6d53dcddb4847ddd9cdddddddcdd8d89ddd6d3d4d 0x1470569ba8290ca7862b1a7c086b9c86a52b857b43429316b20c54137ac5389460 0x45c0d0d331d7d2d4da7c7cddddc4dd0dd3dad5d35dddd 0x9ab406c718273ca185244912685b28a01765560b734793b6b20c54531aca389460 0xd0ddcdad3ddddd8ddb18dddad5ddddddcdd1dd23ddd9d 0x1928a467035382764ba57c20546803b9a6414391b70b1586832a72715a804693b2 0xd9ccdadbdcdd5db5dddd5dddccdcccdddd7ddd91ddddd 0x36219a045781b84529a67c2b094a0345a186b924370a175878291381646b750b32 0xd69c3bddbcdcc8d6c65a6bd5cccccc38dcbccc0dddccc 0x36219a045781b84529a67c2b094a0345a186b924370a175878291381646b750b32 0xd69dddddbdddd8d6d65ddbd5dddddd38ddcddd0dddddd 0x3a1296054871cb8752a49c230875073a42564913a801a63c2b19887b6496730b52 0xdbb8bdbddcd1cddddddd4dd4cccdd9dddbcdd60b6dccd 0x36127a504981a49572b69c428035058342763819b706b18a137499a0b46a755832 0xb7ccd2db8dd1d7b6d8dd6dddccccccdadccc0dddadccc 0x3921a704586146782ab55c2b8074039a17685932470864915261a7136490b5a832 0xdabd3adb4cdccd8db9dddbddccccc9dddcccc0dbdacdd 0x1835692407a3625a7b90ac20549704719258937b140b1738523466a8498a3c6512 0xb6d4a6ddddbbcdddcddb4ddddc0dc86ddcdcd0cdd6dcd 0x1835692407a3625a7b90ac20549704719258937b140b1738523466a8498a3c6512 0xb6d4a6dbddbbddddccdd4ddddcddd80ddcdc8dddd6ddd 0x37219a045861645b29a75c3b0946079413a8b952670a261887154673158ba30b42 0x2dccdb426c8cca8dcc4ddbddccdcc8dd8cbccd0dd9cdd 0x1054763ba82746b90523921c685ac8a1072b08a5734293a6b70c54967ac138b460 0xdd5dddddaddd3d9ddd5833ddddcddddddddddddddb49d 0x1a3956c0b82906ab5423421067b8c891a62b0875434b9c76780ca2963a31b5a410 0x45d8ddd3dddddd4dd7ddccd7cdd4dddd3dd85dddddd9d 0x1a64073b582705c986ab961c085bc381a72b827ba3459276a50c249670c1383469 0xdadd30dddddd0d4d0bdcbcddb9c4dd4dddddbddd034d1 0x1823a49056734865ab299c2540a60761a358562b41041938238b78703b675914a2 0xbbb77adddc8dcdd9ccdb9dddcccc7cd7dccc0ddd718dd 0x3a12980456715a4627b89b5760380378a2b66531780b27a131a54961a480b54932 0xddd4d94ddddbddc9ddcd9dcdddcdcdcdddddddddd49dd 0x163b57092a832796ba458c1450970a576914452631023876a134881639704bb5a2 0xdddca49d2cacc8a8ddd4d4d2cdc8ccdddccdd0dddb8cd 0x195386702a43269ab7546b1540870749a318528971042a36137586803a195bb462 0xdcbcddcddcadc6a4cdc6cdd2cdcd8dddcddb0dddcd6dd 0x362179504a817956a2b43c29805a0b84519682a3b7063a191b234780b396147652 0xd7bcbd5d7cdacdbdc4daddd4ccdc8c7ddccc0cdd87dcc 0x37218a05496175294a869c380a56046a31b8962b370b75a1317459217568b40932 0xdddd48d2dc7bb5ddd6ddddd4cdcccdd2dccddd0dddcdd 0x17a946c0b82904a285cb4a10c85bc581692b85b763c29376b70454697a2138a450 0x7d50ddd33d5dddddd7d3d3dddddd6dd62cddddddcddd1 0x1a4bc973582704a6259b5cb168049386a72b8570634901760b2a54b38ac128436c 0xddddddad8cddd2dddddddd3dddddddddddd5ddddddddd 0x1a7906c2b857345c8a2b42106859cb81506986b50342937ab0a954937a7c381462 0xdddddddd3dadddd0dddddddbdcdd9dddddddddd5cddd1 0x4930567ba8270ca9861b621c0b589c8257ab86a543402376b70c54931581392c60 0xdddd1dd3d4dddddddddd9ddadddddddddd1d3d2dddd9d 0x17950a3cb82937a6042b4218b056c681572b8604314c9372b71c52547aa1389860 0xdd0dd5dd8ddddddbdbdd63dddddd5dddad6dddddddd9a 0x1798063ba42907ca862bab1c0852c281573b62a09345937b079c54b67ac2381460 0xdddda8d6ddd43d8ddddca3ddddcddd4ddddaddddd5ddd 0x1a8247b6035326b947a89c104576034a56b153b1470892676135827159803a94b2 0x9acddd572dadd7dddddd5dddcccddd2d8cddddadddcdd 0x1a34b760c8970ca9852b921c685b68a1c72b0975a342937cb80c54a375b1329460 0xdd5ddbd3dad2444bdd5d6d0d0dddddddd6ddddd36ddd1 0x7abc06534819013a85cb6217b85498c1a327b405634c9276b70956932a1c82ab60 0xddddddddddd2d586dd5ddd3dd946ddd7ddddddddcddd1 0x1a34892705c3487b52a6921045780567a1b89b371a03b2468143796a41805693b2 0xdaddcd9ddddbdb5cddd5ddddd6d9ddd6ddddcd9dcdcd8 0x1a34892705c3487b52a6921045780567a1b89b371a03b2468143796a41805693b2 0xdddddddddddbddddddddddddd6dcdddddddddd9dddddd 0x1034c652b8970ca4263b613cb85a9581a72b8605a3294176b7ac58047ac1359460 0xdddddddd0dddddddddd6dd2ddd283ddddddddd34dddd9 0x193a48260573465a7289ab140586025b867135124806b9a8143679a03c735a14b2 0xdddd2cddddcdddd9dddd9ddddddd8ddd7ddcddd8ddddd 0x1ba90635c82704a98b23421c68a9c7819b258605734523b6b70c54792aa1386410 0xddddd9ddddddddddddddd3dddddddddddd5ddd6dddddd 0x1754093ba8290ca6857b421c6b58ac812367760593459836a70c54972bca381460 0xddcdddd9ddd6bd4bdd3cb3daddc4dddddddddd2dad4d1 0x1734b6c0a8596ca78b244210685b9c81572b8675a3429376ba0c54937ac138b460 0x3dddcbd3dddd6dddddd9dddad9ddd2ddcdddddd56ddd1 0x193bc675a8070ca9568b421cab089581b76c860543409376b70ca4932ac1382465 0x3ddd5ba3dddddddddddd9ddd4ddd8dddddd2dd23add91 0x1359b6c2a80705a9362b4a195b68c281a73b86b043459376271c54807ac1389462 0xdddd2d860dd5d6447addbc2d4dd48cdb5ddabdd05d0dd 0x1b9802c6a357c0a98b244c10a859a863072bb651734293c6b708545a79c1389460 0xdddddddddddddd7ddd5ddddbddddd2dddd6dddddddddd 0x1a390642b85704a986256210b845c981572b86057345c3b6b70ca9c37a4138a960 0xdddd9dd3dddddd7ddddd5dad2cddcddcdddd3dd3dddd1 0x139405cba6290ba386524610285bc316a78b8902a3459b76b70c94137ac1389460 0xddddddddddd82ddddd7d2dd8ddddd52dcdbddddd5dd3d 0x3a74b6c019570ac9815b92106b58c3815a2b76b803459286b70c54972ac3a84761 0xdad03dd8ddadddddddddddddddddddd3cddddd4d6dddd 0x3821a6450971a52908b49c520376067134584827b60719385b21a96ab3a6748152 0xbbb6badd7cdcdd9ddddd44ddcccd6dddaccd06dd0dccd 0x17638a2094534265b9a7ac1045960b9372184956a10a23574b13817856863a04b2 0xddbdbdd6ddbdddb7dd9d7dddccdcdddd8ddddd0dddccd 0x1a765940b8c90ca6852b201c685b9c81a56bb271a3439076a27c5b9075c1383462 0x2ddd25d33dddddd48d79ddda4ddddd6dddddd43d43d9d 0x1b940537a82965ca032b0714685ac381572b86b193459b76b2369c9a78018ac460 0xddddd0dddddddddddddddddddddd2d4dd3ddddddd5ddd 0x9a3406cb582706a8532b4210685bc891a76b580b93429376b70c54937ac128a460 0x3dddddd3dddddddddbdddddddd54dcd9dd1ddd23ddddd 0x1a97b63058270ca9642b421c68508ca1572b05a463429376870c5b947ac128ab69 0x4bdddbd63ddd03db8ddcbddd0dcdddb9d40dd3dd3ddd1 0x1a3076c8b5270ac9862b4215086bc681a72986957340b39ab70c52937ac135a460 0x3dddddd3ddddbdd45ddddddd49d4ddddc44dddd3d8dd1 0x362179540a817582ba46ac20935704315b863928470a16c5761b88236470b39a52 0xdddd4bd9ddddddd67ddadd4ddcdddddddddddddddddd7 0x17b2a30985432954ba68ac15409603876149ba1375092468159a782346703bb5a2 0xd7d5dddb2cd5ddd7dd1dddd8dccdcc82ddcdc0dddbdcc 0x17b2a30985432954ba68ac15409603876149ba1375092468159a782346703bb5a2 0xddddddddddddddddddddddddddddd78dddcddddddbddd 0x9a7856c4b3210ca38b2692046758ac86312bb70543429376b70955901ac128a46c 0xd0ddd1dddd3dd5ddd7dddddddddd8dddc3dddddddddda 0x1a3406c5782c0a59842b42106859c681a529850b93b2937a470c5b967ac128a460 0xdddd44d3ddd3dd4ddd7dddd7b9ddddbddddd3dd33d3d1 0x1739b6045825a409368b9a12cb48c856072b58b2374ca376b20c77195a9138a460 0xdddd19ddddddddddddd6d0ddddddddddcdddddddddddd 0x3a12785409618765ba2439b0247c0ab259674a163801935837a146789480b3b152 0xddcdd2ddddad4ddddd5dd5ddccddcd6d8ddbddddddcdd 0x9054c6ab783703ab8526491c685bc283a19b8605ba4b9376270c549015c138a462 0xd0202dd6dddd6ddddd5dcd2dd7b4d2dddd1dddddda4dd 0x1a304695b82405a7862b921c085bc581a72b847a9390b376b40a52637a9138c410 0x3ddddddddddddddd4dd6dddd5d5dddddddddddc3ddddd 0x3a21870459619a45b876563970bc0a386147953278012b56214a9a637490b58a32 0xddcddcdddcddcddccddddd4dddddddddddddddddd8ddd 0x1a4906c3b82704c9362b9216084bca81573b80a57347b326b70c54958ac128a469 0xdddd9dd6d9dddddd0ddddd3dddddddddd5dd5dd5dddd1 0x16784a09235325796a848c154097035b69a1b92314025a68314868174a703bb562 0xdd4ddb7ddcdddddddd9dddd2dcdcddddddcdddbdddddd 0x1697084ab32734a9862bca12085b0861472bb625834c9376b70c55907ac138a469 0xdd5ddddddd3dddd4dddddddd5db5ddd9d3dddddddddd1 0x1a64b950782709568a2b921c6854c7845a3b06b5734a932637bc5210b9c138906a 0xdddd1ddd0dd3dddd8ddddd0dd7cdd4dddddddd4d6ddd4 0x1470b632a8970ca9852b951ca8602681354b869173450327270cb4b09ac1689465 0xddcd9baddbdddddbda2c332dddc4dddbd3daddddadddd 0x19640ac5b8275ca9468b41cb0a589281a73b80b523459176670c52397ac1384260 0xd3dd2daddddd3ddd7ddddddddddd8d23d8dddddddadd4 0x19640ac5b8275ca9468b41cb0a589281a73b80b523459176670c52397ac1384260 0x6ddddddddddddddd7ddddddddddd3ddddddddddddddd4 0x1a7946c038270ca4862b9150bc46ac81542b052763961b72270c54937aa9381860 0xdddd34dddd8ddddddd5dddd3cddd9dbdcddddddddddda 0xa4c6032857157028364b276a130c84163a5bb12c43a75831546c0c08b4ba971726 0x99cd9b9910d99ddd9d99cd89d9bc9dd9b2dddd1d09d9d 0x69415b30c787bc820143163c20b506c5379297824b04cb27a7389b812996455a6c 0xdadd1d9dddaa9ddddddddd2dddddd1d8dd0d0d5da06dd 0x68c1a53092795b8ac71016b53c470746ab8248975a01c695918b3407ab56b8a24c 0xddd3d4ddddddddddddddddddd3d4dddddd2ddd1dddddd 0x329ac681407425a97c68136598ca40a37c68896170143927c8750b0a16a4253529 0xdd5bdcddd0ddddddddd5d2dddddddddddd1ddddddbddd 0x2cb463798a527c148396391c7a8580914731c92607256038a5c90a576b3641c82 0xddddddddd0ddddddddaddd2dddddddddddd1ddddddddd 0x5a06b917324b7a03286495341760b165243a87c2132659a404bc13ab9c09a68c57 0xdddddd0ddd2dddddddddddddd1dddddddddddddddddd0 0xa74c0b69851932875c0ba328056b1c02b975597b48ab371918492a3c471254ac20 0xdd4dcd6dddddddddd16ddddd63dd060d1d28ddddd6ddd 0x786bc542a9138952b41c57201b694312a97b8c63154976ab69c8a8735a5b3c4082 0xdcddddddddd00dddddadd4dddd2d1d0dd3ddd0ddd4ddd 0xb79152a8c4287c13b49a075918c24901c5bb64a158925a3c723a874ba065cb937 0xdddddddddddddddddddddd3dddddddd1d2dddddddddd0 0x63749b52c1a257b98c3a8154ab69c463ba90ab5236c716230385261ca99847754b 0xddddddddddd1dddddddddddd2ddd1ddddddddddddddd0 0x794c0b816a562b9438c1a780214b160bc798a692841254bcca8694975ab0675a32 0xddddd0ddddddddddddddddddddd3ddd1dddddddddddd0 0x794c0b816a562b9438c1a780214b160bc798a692841254bcca8694975ab0675a32 0xddddd3dddddddddddddddd2dddddddd1dddddddddddd0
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
def ops : List Action := [⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10, 13, 12, 14, 16, 15, 17, 19, 18, 20, 21, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
⟨3582863703491088,#[0, 2, 1, 4, 3, 5, 7, 6, 8, 10, 9, 11, 12, 14, 13, 15, 17, 16, 18, 20, 19, 22, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩]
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
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1344) (decoded [7, 193, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1156, 1540, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5248, 5632]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1156, 1540, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5248, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 1344) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P1344
