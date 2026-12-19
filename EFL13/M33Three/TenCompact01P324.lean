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
namespace EFL13M33Three.TenCompact01P324
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 324, 770, 3073, 6146]
def xs : Array Nat := #[1036, 4108, 1044, 4116, 1060, 4132, 1048, 4120, 1064, 4136, 1072, 4144, 28, 44, 52, 2060, 2068, 2084, 2072, 2088, 2096, 5128, 5136, 5152, 1156, 4612, 2180, 2564, 4228, 1540, 1600, 4480, 2624, 2432, 4672, 1408, 5184, 5376, 1664, 4736, 5248, 5632, 644, 5124, 56, 2688]
tenPlans 0x1500038a020a12c014809401a02a014402c04901300a408c01900c090845022212408484a105042810830414206104881440600d005801c81810c205042880c106204842480a105201840c 0x300540090044021010408104042011004800b00540090044021010408104042010c0050024011008404102041010804302140090044021010408104021800a20480220108080830414009004402101040600280120084030014009004402100c00500240110060028012007 0x9ab406c718273ca1852449132685b28a017655760b34793b6b2054531aca389460 0xdd5dd0dca31dad5ddd6bd1cdaddddd2d9add5ddc32dd1d 0x1928a467035382764ba57a210546803b9a6414c39170b158683272715a804693b2 0xccddc9ccd9dbdddb7d57ddccccccd09d7dccccccdd7ddd 0x3a1296054871cb8752a4962430875073a42564a913801a63c2b1887b6496730b52 0x8cc5bbbbcdddbcddddcd8dcccdd9d60cccccccccbbcccc 0x37219a045861645b29a75832b0946079413a8b695270a26188714673158ba30b42 0xcccccccccacc4dbca9ccc4bcccc8c90cccccccccccbcc9 0x3a12980456715a4627b89452760380378a2b66953180b27a131a4961a480b54932 0x4cccccccbbccccccbdc8bcccc9ccc0cdcccccccccccccc 0x1652b80934c34579ba26a91245087063829174a1768023a5851466793a804bb512 0xccdcabbcdd9dccbbddccdcdddcc8c0ccccdc7cdcdcdcdb 0x381297405a61562b97a84962b305a0b8a92373c1a480857413194260758b641b32 0xccddccb6d7ddddddd9d4ddbccccc0dddddccccccddbddd 0x195386702a43269ab7546a12540870749a3185c2891042a3613786803a195bb462 0xccddbbbbd9dddddd6dddddcccc8c0dd6ddccccccddddbb 0x362179504a817956a2b434279805a0b8451968c2a37063a191b24780b396147652 0xccddccbb6d4d88ddddd4adcccc8c0ddd8dccccccddd8dd 0x1a2643b90583c4a926b7871204596065314b79c82150532871a7879a46805b63a2 0xccdbacdd7ddda5dd9dd8d1bccdd8d0dddd7cccccdddddd 0x1a69b750482c04a8365b42136985bc891a72b0687b3425376b2054907ac138a269 0xdcdddddda30da9934d2737d0dd9d3bd4d1ddddcdd0dd4d 0x1a4bc973582704a6259b52b3168049386a72b8a57034901760b254b38ac128436c 0x3c02dcc5d92d88cc5dddddd6add9359ddddddddcddd95d 0x1963a8b2054324795ab67812045a6053a94816b279a09324861a781347605b7382 0xcc9c7ccbccdccccccc8cccbcc8ccc0cccccccccccccc7c 0x1a96b730842904a6752b4213c6b58bc81a726098753459376b2054962ac138a410 0xcd52ddcdaa2da8d35d38d7c0dddcdbdd6d0dddc63ddd8d 0x1a34892705c3487b52a69612045780567a1b89cb37a03b246814796a41805693b2 0xccdddadc6ad69dd2b8ddbdddd9ccd09dd8dc6cdcdddddd 0x736b09c1a4290ac38526421a76b589b81a7258c67534a9376b20549320cb388461 0xcd5230dddd28d38dddddd5cdd4dddbdd9ddddd1cd5dd8d 0x1837962a05432ba58679a912504760691b5475a6281034287b3187a049915863b2 0xccb88bccccccdccccb4ccbcccccc0ccccccccccccccccc 0x9a3406cb18270ca482b392130684b8521a76bb96053c29376b7054957ac1382460 0x5ddddd55addda44d476dd4c5addd31b5dcdddddcc5bddd 0x372198045a61578496abb6538094a0496318735b24802a617ab211735487950b32 0xccccbccbc7ccccccccdbadcccccccc0cccccccccccccdc 0x1049ba3568290ca6543bc21386b57a581372b8740534092362b09a96c7c1284810 0xdaddcddcdadd88bddd2addddddddbdda9ddadbcdddddd4 0x1a4506c3b8970459862b92130486bc683572b876b9342739ab2a5a147501985460 0xddadadd1adddd00dddab2dcddadcdddaddcdcddcdd3dd5 0x1a4b06c538240a798623691372850ca81b795826053c59b46b70a4902ac138a46b 0xddddddddbdd4ddd36d339dcadddc36dddadd9ddccddddd 0x1a4b06c538270cab892324130685ba5817b6987605343b726a20949b75c138a460 0x5d9dd9dc9d9dcd93d96d49cad42dd9d49add99dcdddddd 0x193b0a4758270ac6842b4213c6b58cb81a729896503459376b0152937ac138a460 0xddd2d0ddda2da6dd5ddd6dc6dd9d3bddddddddcbddd68a 0x1a3b5967482709a682539213c685b4c81562b8c507342b376ba0249a70c138ba19 0xc907a0c9addd9dddd00dd0cd44d23db4ddd4ddcddddd4d 0x413096cba82b07a3692c623a47859c581a72981b543c21b7672050538ac6349160 0x5d5ddd5d0ddd889dd7ddddc7d95ddddd9dd05dd8ddbddd 0x1039b7c6a82904a63bc742137cb58c581a72b816053409267b2055892a14383460 0x5d564d3ddddd86bddb2dd6d6a58dd7d49d57dddddd4ddb 0x17638a2094534265b9a7a812045960b9372184c95610a23574b1817856863a04b2 0xccb5cccbbdd6d5ddddddd9ccccc88d0dddccccccdddddd 0x1a3b06c5892c048b5623421960b589c81a725ac87534b937632074902ac1384a6b 0xdda24dddda26ab0dd7d8d57ddd9dddddd14ddddbdddd8d 0x1a384650bc2907a4832b42b3c6850c581a72b0a6b53c29176b7054307ac1259468 0x5ddddd3dddd6dd8dd76d37dda8dcd3dd9dddddd8ddd69d 0x1a37c65b492704a5862b4213c065bc891572bb80a53429376b7024937ac138a810 0xad9dad88dad6d9d94dddd5d0d69c36b4ddddd9bddddd46 0x9a7856c4b3210ca38b26920c46758ac86312bb97053429376b7055901ac128a46c 0xdd3dd05ddabddd8d5dd7dddab58d8bdddadddddd0d1dbd 0x1a3647509c2407563c2b9013c6b58ca81562b84ba53c29376920b4867a7138a410 0xadd7dd4dd707888d2ddb37ddbd8c3bad8d0d8cdbddddcd 0x1a30b7c958290c5683244b130685c9c81572b815743420376b2054937acba1ab60 0xadddaadda7dda6dd2dd7ddd6d8dddbad9d46ddd8dd9ddd 0x1b97c635a80750a98b264213c085ac081672b8b61534b237627054907aca381469 0xa9dd4d9d269dadd3dd3d25ddb4dcdddddd5dd9dd35dddd 0x1a59b670482407a9863b9253c1b07c481a73b846b53c29176b7054950a2c38a869 0xd83dddda386add86ddd30cddd3256d5dcdddcddddc1dd 0x1ac54b3078270ca486922b16c93409581a46b0a678432bc769c2545b7a15380a6c 0x5d87ddd5d6ddd0d8d8dd61d9dd5db29db10dd5ddddd9dd 0x1a630bc9482907a6352b42c306b58c289a73bb9805a4513762705416a7c238a960 0xdd5ddddddaddd8dd58ddd7ddd4dcbbdd1ddddbdbdddd8d 0x9a7046c5b8246ba782c39213b07c8c081ba25846753b293769a254057a861c1460 0xdadd14da3ddadd3dd3adcd5dd0d531ddd3dddddd5d6bd 0x1697084ab32734a9862bc9132085b0861472bbc62534c9376b7055907ac138a469 0xad52cd5dddddadda5dddd54ad5dc06ddd15dddcd4dddda 0x1a7046c358290ca4562b46132075892815acb528ab3c09876b7054967ac1283460 0x3daddbdddad6d8d3cddaddcbdddddb3d313d9ddcdddddd 0x3621a9045871a65728b095b370248084531763cb748012764ab616839491a5ac32 0xcdddcbc9ddddd4adddddbbccdcd9dd0dddcc0dd0ddddda 0x95704a2168b70ca4863b9213c04a8a3168b24869b53952c76b7854107aa53c9021 0xdd35d3dd31dd10ddd2bddcd6d1dd53dd9dddddd3ddddd 0x19640ac5b8275ca9468b46c3b0a589281a73b820b5345917667052397ac1384260 0x2dd3dd02d3ddadddd73a6ddd923dd6dd94d23ddd8dd1da 0x1723460a9853c697b2a4a821504960854b7315b972a0a3167293816738854605b2 0x9cd6dbddddd655dd9dcdddcccdd8d50ccccccccccccccc 0x8a1b4563792409a65c2b52137b8c0c983642b048a53c2537697ba4c01a0128a965 0xadc7add9ddddd00dddd7dd6dddddb1ddd1dbcd0d0d9dd8 0x107946c3a82b0c7986244a137286938ba91252760b4a053b62805453b9c1a79460 0xdd5ddddc5dddcd946bddddcddd5d3dd15ddd57dcddddad 0x904b5167a8273ca620b1921c3685a6c80572b078a53479362b20541ac5c3189460 0xaddc4dc1bc11d8bdd81ddb3dd42bddbd9cd4ddcddd3bdd 0x371269054a8187265ba969a320854045923b75c8a16038971b728176a464930b52 0x4cdbcbcabdbdddbdbd8dadccccccd40dddccccccddddd8 0x10c5463ba8290ca4852b2713c684a9b85a7618260b3029376b7954107ac138546c 0xddddddcb5ddcc4534767dddb0dd2dddd0ddddddd3dddd5 0x1479c63ba82704a9862bb203c5968c821a359ba6053459136b7854027ac1287460 0xdd4d407ddd26d0dd6d535dd5addcddb4dd3d09bdddd1d9 0x147096c5b82705a9863b96130a852c381256b8a9b23c20746b7054a375c1389460 0xadd44d3d43dd54dddddb75cab4dcdddddcddaddccddddd 0x1a7489cb36250ca6832b4213067989c815a2b3a6058459b76b2054932ac1a78460 0xdd2dddcdd27d6d34dd76d0bd49dddd4d1ddd7dcdddddd 0x54a6c9382b0c49836b721b5683a7980c72b5914c70572936bb0124501ac1a69483 0x457614a0dddaa316dcdaaddd2d6d01dd9cddddddd81dda 0x946c1382b57a9862b150b43658a285976b3102c734a9276bb0c545018a193946c 0xdaa3dccdd114dddddd3844ddd4ddddd40dddddadda81d8 0x7436c1582b0ca0846b322a06b518981976b5457c14b29376b30a54801aca299063 0x1d4134c0ada959dddc5ddddddddd2d94dcdd2dd5ddad91 0x74a6c1502b3c40896b121b260a85980372bc947c932a9376bb8c54a31851679460 0x5d46ddd1d4dd53d35d48a5dd8da53dd4addd200dd3da98 0x1a75063c982c04a98b234683b2159c3815a29170a3b4965b7a0b54c62771384860 0xdda240dddd86dddddbdaddbdddd7ddddcd4dddd7d5cddd 0x10b94675a8270689342b4213c685bc581a7230a875bc2937642050b695c1389460 0x5bddddbd9316d94d44dbddcdaddc3bddd1ddadcddcddd9 0x1470569ba8290ca7862b1273c086b9c86a52b8a57b3429316b2054137ac5389460 0x14c45cd43dddd01dd4b77cda4dd35d4dcd0ddcd3cd5dd 0x36219a045781b84529a67523b094a0345a186bc92470a17587821381646b750b32 0xdcd3d69c66dddbbd89d6ddbcdcccd903ddccc8ccddbdd9 0x36219a045781b84529a67523b094a0345a186bc92470a17587821381646b750b32 0xdddddccd6dddddddddd6dddddcddddddddddd8ddddbdd9 0x36219a045781b84529a67523b094a0345a186bc92470a17587821381646b750b32 0xdddddd9dddddddddddd6ddcdddddddddddddddddddbdd9 0x3a1296054871cb8752a4962430875073a42564a913801a63c2b1887b6496730b52 0x8cd5dbdbccddbdd999cd1ddcddd9d60dd9ccccccbbccdc 0x3921a704586146782ab55a23b8074039a1768549327086491526a7136490b5a832 0xddcdddbcddddc9bc6bd9bdbddcd9d0dd1dccddccddccdc 0x3921a704586146782ab55a23b8074039a1768549327086491526a7136490b5a832 0xdcddddddddddd9dddddccdbdddd9dddd1ddcdddcdddddd 0x1835692407a3625a7b90a62105497047192589c37b40b173852366a8498a3c6512 0xcdb4bcca88dbdddbbdddbdcdcdc880ddddd0cc0ddd4dd4 0x37219a045861645b29a75832b0946079413a8b695270a26188714673158ba30b42 0xccdccdcdca3dcbb559c5c4bcccc8cc0cccccccccccbc59 0x107642cba8570ca4892b42139685a9c86a52b8a45b3952376b7050137ac1389460 0xddddddd1dd1dddd3dddddd9ddd2ddddddddddddccdd6dd 0x1823a49056734865ab299721540a60761a3585c62b104193823878703b675914a2 0x7cbbbbbcdbdbdda9db4dbbddcd7c0bd8ddccccccddd4dd 0x1823a49056734865ab299721540a60761a3585c62b104193823878703b675914a2 0xdd8ddcbbdddddda9dd4dbdcddd7dd7d8ddccccccddd4dd 0x163b57092a832796ba458a12450970a5769144c5261023876a13881639704bb5a2 0xccdddcdbbddd9dbb8ddd3d4cc8ddd048ddcdccccd4dddb 0x1a34b60958270ca9852b4213c685b7c89a12b8a60b3452376b7054732ac1389460 0xddcdddddd16ddddd76ddd09d4dddbd1dddd7ddddcddd9 0x1b7906c4a82a3c89062b42639785cac81562b5780b647913bb205a5623c1389470 0xdd52d00dd3dd595d43dddddbdd5ddddddc4d5dddcdd1dd 0x381297405a61562b97a84962b305a0b8a92373c1a480857413194260758b641b32 0xdcddddc6d7ddd5ddddd4d6bddddd0ddd6ddcdddcddbddd 0x195386702a43269ab7546a12540870749a3185c2891042a3613786803a195bb462 0xccd7cbbcb9b5ddbb6ddd5ddccc8d0756ddcccccc75ddbb 0x195386702a43269ab7546a12540870749a3185c2891042a3613786803a195bb462 0xdddddddbddd5dddddddddddddd8ddddddddddcdc75dddd 0x362179504a817956a2b434279805a0b8451968c2a37063a191b24780b396147652 0xccbbdcbb6d4d58d33dddadcdcccd0dbd8dccccccddd8dd 0x1a8247b6035326b947a8981204576034a56b15a3b17089267613827159803a94b2 0xccdc9acccdc75d4cb4ccddbdddccc0dccdccdccccdc495 0x1963a8b2054324795ab67812045a6053a94816b279a09324861a781347605b7382 0xdd9d7ddbdd1cdddcdd8dd1bdd8ddd0dd1ddcdcccddcddd 0x1a96b730842904a6752b4213c6b58bc81a726098753459376b2054962ac138a410 0xdd52ddcddd0dddd3dd3dd7cddddddddd6c0dddcb3ddddd 0x1a34892705c3487b52a69612045780567a1b89cb37a03b246814796a41805693b2 0xdddddddd6ad39dd2bddd31ddd9ddd09dd8dc6cdcdddddd 0x193a48260573465a7289a71240586025b86713b512806b9a814379a03c735a14b2 0xddd79ddc997ccd4cd49ddddddd8d0dcddcddddccd86ddc 0x1359b6c2a80705a9362b421095b68c281a73b8a6b0345937627154807ac1389462 0xddd4ddddd16d8dd67dc5cdda48dddd0dc4ddbd5cdd5dd 0x1359b6c2a80705a9362b421095b68c281a73b8a6b0345937627154807ac1389462 0xddddddddddd689dd4ddd5dcdd48dddd0ddddddd5cddddd 0x1049ba3568290ca6543bc21386b57a581372b8740534092362b09a96c7c1284810 0xdadd4dddda1d86bccc2addddddddbddd9cdadbcdddddd4 0x193b0a4758270ac6842b4213c6b58cb81a729896503459376b0152937ac138a460 0xddd2d0ddda1da6dddddc6dd6dd8ddbdddcddddcb4cd6da 0x1c794630a82706a8952b42130685ac895a32b0a87b3c295767205416bac1389460 0xdc5ddbd1dd16dd4444d3dddbd4ddcbd4dddddddd3dddd9 0x413096cba82b07a3692c623a47859c581a72981b543c21b7672050538ac6349160 0xdd4dd5ddddd889dd7daddd7d95ddddd3dd05dd8d4bdad 0x1039b7c6a82904a63bc742137cb58c581a72b816053409267b2055892a14383460 0x5d564d3ddddd86bddd2ad6d6ad8ddbc49d57ddddcd4cab 0x165897b2a3c3475a28069a1250487036712a82b93640ab746341868041975a53b2 0xccdcdddcdd155c8994ccd1d04cc9dccdd9dcdcdc0cdddd 0x1074563ba82708a9652b4213c685bc981a52b0a97b342837652070748ac1399460 0xdddddd99dd16ddd3dcdcddddadddddd4d1bdddcd3cd6d9 0x3721a94508615a42b68949580236a0b1986a76c23480172396ba7a758390141b52 0xdcddcdbb7dddd5d448dddddddd7dd0dd7ddddccc4ddddd 0x1a3906c5b82907a58b26421306857c581a72b81605342c376b7024935a1938a460 0xdddd4dddaad6dd9dd7dddbddd4d23dd4dd4dddddcdddbc 0x1a37c65b492704a5862b4213c065bc891572bb80a53429376b7024937ac138a810 0xdd9dddd8dd16d9d94cddd5d0d69d3db4dcddd6bddcdd46 0x173b6a20849327485ba66921054a80a4879153ca421098157b23617346693a05b2 0xdddbdddbdddddd6ddddddddddddddddd7ddddcdcdddd8d 0x17b2a30985432954ba68a8125409603876149bca135092468159782346703bb5a2 0x5c7dd7dd7ddd7ddad6d75ddcdcc7d0ddddcccdcddddddb 0x1a39b6c048270ca9865b64130cb98a821574c016b83429376b7054937a1238a260 0xdd5dddbddd5dd252674dd5dad4dd3d5ddaddcddc55dcdd 0x1a30b7c958290c5683244b130685c9c81572b815743420376b2054937acba1ab60 0xdddc4addd7dddddd2ddd67ddddddddad9d46ddd8cd86dd 0x3a12785409618765ba2435b60247c0ab259674ca16801935837a46789480b3b152 0xdcdddbddddd1dd2ddddd1dddddddddddddddcdd8d8ddbd 0x1ac54b3078270ca486922b16c93409581a46b0a678432bc769c2545b7a15380a6c 0xddd7dddd5d1dd0d8d83d61d9dd5dbd9db10dd5dd3dd9d3 0x16784a09235325796a848a1254097035b69a1bc9234025a6831468174a703bb562 0xdcdddc4d6dd7bdb8dd4dd1dddcdddd881dcccdccd5ddbb 0x1a7046c358290ca4562b46132075892815acb528ab3c09876b7054967ac1283460 0xddaddbdddad6dd43d4d7dddddddddd34d13d9ddcdddddd 0x3621a9045871a65728b095b370248084531763cb748012764ab616839491a5ac32 0xdddddad9ddd29dadddd5ddccdcddddbdddcc0dd0dddd5d 0x19640ac5b8275ca9468b46c3b0a589281a73b820b5345917667052397ac1384260 0xdddddddcddddadddd7da3cdd9d3dddddddd2ddddddddda 0x8a1b4563792409a65c2b52137b8c0c983642b048a53c2537697ba4c01a0128a965 0xdd97add9dd11d00dddd7ddddddddd1ddd1dbcd0d0d3dd8 0x1c39760b582756a9842b4210368a9ac81072b8c57b3423096b2a5a967cc1853460 0xd9dddddddd13d9dd47dbd5db5dddd43ddddddddd4ddddd 0x371269054a8187265ba969a320854045923b75c8a16038971b728176a464930b52 0xdddbddddbdddddddddddddddddddddd1ddddddddddddd8 0x54a6c9382b0c49836b721b5683a7980c72b5914c70572936bb0124501ac1a69483 0xd5d61dd0ddddd316dddaddddddddddddddddddddd08dda 0xac059b2176496012b85c51a67234bc87a4b122a9b465c067449c160851a57c9280 0x3dd3dd3888d3333ddd373dddd3ddd3ddddddd01d2dd2d3 0x4016b5c82a3b089163a56a4c895325894b32a2b170403a6c1a4835b07916c249c8 0xdddddd77ddddddd6ddd57dd0ddddddd0dddd2dd1ddddd7 0x4016b5c82a3b089163a56a4c895325894b32a2b170403a6c1a4835b07916c249c8 0xddddddd7dddddddddddd1dd9ddddddd0dddd2dd1dddddd 0x7483acb51209482301ba1ab62358c90a3b27c5147c279c8348290a7c5609844a3b 0x6dd0ddd1d4dddd66dd5dddddd1dd06dddddd1760dd9dd5 0x7483acb51209482301ba1ab62358c90a3b27c5147c279c8348290a7c5609844a3b 0xddddddddd4ddddd67ddd6dddd1ddcd6ddddd1dd0dd5ddd 0xbc5a362174059120c3671493b682727a6bc846539bcb4c50172495190a0a473a96 0xddcdd93ddcddddd3dd8dd0ddd8dddddddddd2dd0db1ddd 0xbc5a362174059120c3671493b682727a6bc846539bcb4c50172495190a0a473a96 0xddddddddddddddadddddd0dddddddddddddd2dd8dd1ddd 0x8bc37215945cb23a74834c17ab0971058249958310b4587a94a203bc192bcc673 0x10d1dddd6d6d2cddddddad2addd9adddddd6dddd6662d0 0x156b439a87c8a596432cc92b17346874519b362ac715cb13a89c72b637685454a9 0xd0ddd2d2dd0d0a40d0a0dddaddbddddddd000dd0d1add0 0x5bc9140678acb7a684297845a0619690418a50cb51487c56b9ab73c526978b4a30 0xddb33323ddd3dd3232bdd3d2d3d2dd23dd330dd0d12ddd 0x5386012c749a6083c297056491c87ca7542132a4b31c1743965b03a08789a65602 0xddbddddbdddddddddd6dd62dddddcdd0ddddadd1ddcddd 0xc0a68357491415096327c86a9273524076589743a9c2a9c53c5874028bbc18a630 0xb0dbddbdddd3bbdbdd8db1d2dddd6dadddddd1bd21ddd1 0x5c10a436b272b70314ca094a8b516296457c385c1a4b6c371789c92ba5037a4860 0xd0dddddddddddddddddddd3ddddddddddddddddddd2dd1 0x8ab07632c59746bac390259084b6375ca6890382a4b268a40753495b1407bc261a 0xd0dddd1ddddbdddcdddd1dd4cdddd12ddddddddd3d11dd 0x54b8a16c29021c98a034c563ba8094268593a1239abc435b80b4a1c52968741b76 0xdd7dd77d736dd6ddd7dd3ddddddd7dddcdd1dd2dddcad0 0x1705a9cb3840ca9687528bc53914a3b7a54914c18973518724ab807b69634cac25 0xd0ddddddddddddddddddddd2ddddd3ddddddddddddddd1 0x92b7046ca83a2387b6413cb1795486ac9487019a2b4647c323b2080c1230a5679b 0xdd2ddddddddddd5ddd2ddd6ddd0dddddddddd01d5dddd5 0xbca416973545237ba6997231c05a41a073b660531cb75ac996c242ac3b2814597 0xddddddd2bddddddd8dddd8dddd8ddddddddd8dd0d12ddd 0x8ba906521473704129a585a2140972394056b176b4c8967250ab3783ba38c5c691 0xddddddddddaddddddddddddddd2dddddddd1dd3dddddd0 0x8304a7bc169b76c04293ca1890624293a6b845b08c3237806694a127c834baa571 0xddddddd1ddddddddddddddddd5dddddddddd2dd0dddddd 0x8304a7bc169b76c04293ca1890624293a6b845b08c3237806694a127c834baa571 0xddddddddddddddddddddddddd1dddd9ddddd2dd0dd5ddd 0xba36092457c507681ac9b3814976c49a562c7259cb0b35a47c24378a060b833692 0xdddddddddddddddddd0ddd2ddd1dddddddddddd0dddddd
theorem inkColumns (i : Fin 46) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<46)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[45]! = planes plans 45
    rw [planes_of_ink inkPin (by decide : 45<46)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 46 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 8 matrix strips i=true := by
  change Fin 46 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3021967314924033,#[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 42, 43, 44, 45]⟩,
⟨3582863703491088,#[2, 3, 0, 1, 4, 5, 6, 7, 10, 11, 8, 9, 12, 14, 13, 16, 15, 17, 18, 20, 19, 22, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]⟩,
⟨3582863702569488,#[0, 1, 4, 5, 2, 3, 8, 9, 6, 7, 10, 11, 13, 12, 14, 15, 17, 16, 19, 18, 20, 21, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 46 at i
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
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 324) (decoded [7, 193, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1156, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2180, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4228, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1156, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2180, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4228, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 324) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P324
