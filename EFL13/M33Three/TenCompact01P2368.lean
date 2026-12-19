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
namespace EFL13M33Three.TenCompact01P2368
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 770, 2368, 3073, 6146]
def xs : Array Nat := #[28, 44, 52, 1036, 1044, 1060, 2060, 2068, 2084, 4108, 4116, 4132, 1048, 1064, 1072, 2072, 2088, 2096, 4120, 4136, 4144, 5128, 5136, 5152, 1092, 4164, 1156, 2180, 4228, 1284, 4356, 1540, 2564, 4612, 5124, 56, 4672, 5184, 4480, 2688, 4736, 5248, 5376, 5632]
tenPlans 0xb005402901280540460288124001c5012408a043024410a090844421212088444a105042811030814406106082840c10c0850418812405201882440a203084841420600d005801c 0x300540090044021010408104042011004800b00540094044020810208084021800a0048022010808204082021008604280120088042020810208043001200880420208101060828012008804202080c00500240110084030014009004402100c00500240110060028012007 0x1a75063c982c09a8b234683b2159c3815a2910a37b4965b7a0bc54c62771384860 0x4d0dddd6daddd87badddbdd4d9dd7dd7dd96dd5ddddd 0x1bc40967a82906a835b4213c68579281a76b875ba3459376b20c54932ac1b82460 0xddbc203dd5dd44ad7d9dddaddd4dd0dd3dddd2ddd491 0x1075a632b8c709c852b4213c689bc581a36b86ba73429630b07c549570c1380452 0x40a7ddddd9d64dda3ddaddd49ddddddddddadd5dd4d1 0x1b945673a82769a8bc44213c085ac8a0572b067ba342c3b6b20c54519a16899460 0x9dd9d06dddd2d8dddd83c0d3dadddddd73d3ddd69ddd 0x9450bc71a82701a35cb9213c6b08c826a73b58b4930293c6b796540a15823c1264 0x4d4d4d4d0d3ddddddd6dd6addd4d5ddd7ddd2da05ddd 0x9ab406c7182731a852449132685b28a01765560b734793b6b20c54531aca389460 0xda0dd53dd5d6ddddb1dccdad5ddddddc3d1dd22ddd9a 0x19c4076ba85709a362b4213c085ba8615723587b61429376b20c545a79c1389460 0x92dcd03ddd2b446dbdd36dadda45d0ddddd3ddadd4d1 0x1a40b9c5387936a502b021386b57c681972b89b543432c79270c5460baa1389416 0x42d6a0adda235d4da5dcc6dc6d4dd48ddd3dddddddda 0x1cb94637a82407a852b9513b68a7c281a735860b23bc9376a204549027c1385469 0xd50404c6dcd3dd2ddd6ddddddd5dcbdd0d5dbd06dd5c 0x1928a46703538674ba57a210546803b9a6414391b70b1586832a72715a804693b2 0xcc9ccc9bccc57bdc7cccccccccccccccc7cc09cccc7c 0x36219a045781bc429a67523b094a0345a186b924370a175878291381646b750b32 0xcd69dbddcccd8ddc6cadbcccccdddc8ccbcdd0cccccc 0x793506cba82c016382b42130685b62c5a79b7809a38b95ca720454162ac1353460 0x4d13dddddd8ddd2ddd4d9da41bddddddd1dddbd7dddd 0x3a1296054871c7852a4962430875073a42564913a801a63c2b19887b6496730b52 0xbcbb8dadcc8cdcddddccccccccdd9cccbccd60bccccc 0x36127a504981a5972b69a4b28035058342763819b706b18a137499a0b46a755832 0xcc7cc2bccc1c7bcc8cccccccccccccccccc0cccccccc 0x3921a70458614872ab55a23b8074039a17685932470864915261a7136490b5a832 0xcccbccccccbc6dcb9cccbccccccc9ccccccc0bbccccc 0xc03b5649a72109a872b927356ba87281564b86a5034cb196720ca0932ac1388475 0xdd03a8d8dddd4d2ddd6c4dd4ddddddbcd183d2d6dd3d 0x104b5639a82704a862b9643c285bc381a72b0571a392bc76b10c50967a54383460 0xddd53dd6dddd58a7d1cdcdaddddd5cddd9ddd3ddd49d 0x37219a0458616c529a75832b0946079413a8b952670a261887154673158ba30b42 0xcdccdbadcccdadd9d4ddbcccccdd8ccccbcd90cc9ccc 0x1054763ba82749b05239213c685ac8a1072b08a5734293a6b70c54967ac138b460 0x94d58dd6ddd494dda58dcbdd9c5dc4dddddddd5db491 0x1479063ba82b0ac85232013c6758c5894b6ab67543429376b20c501a75c1389460 0xd9d5ddd7d5d328d87dcdcdaddad8dddddb8dd2ad9add 0x1049563ba8273ac852b9213c685bc081a72b857643429b76b20c54960ac1383459 0x4dd53dd6d0dd5d47dacdc0addc4dd4dddda6ddddddd1 0x841056cba92704ca623921360b5ac283a74bb875a3a09376b50c249251c1388460 0xdd45dd36dddd5dd7dd6ccdddddd92ddcdbdd6d6d82d1 0x9a740632b8c70a58b1392130685bc3815a2b8905734c92a6b70c24765ac1389460 0xdd17ddd6d5d244ddddd5dad23d4dc4dcd1bdb3ddd4dd 0x1a64073b582709c86ab9613c085bc381a72b827ba3459276a50c249670c1383469 0x94ad30d6ddd244d0bdcdcddb9c4dd4dddddbd3d0d4d1 0x193b46c0a85704c6a2b42130c85bc891672b0875a3259376b50ca4937ab1386410 0xd2dddb6dd92d4da7bddddda2cdd22ddcddd3dddd649d 0x1a6254c0b879a5c832b47130685bc081572b86b9a32b9376970ca4a375c1286410 0xd2ad0d3dad9d4ddd7d4ccaddddd2dddc3ddddddd54dd 0x1823a49056734c6ab299721540a60761a358562b41041938238b78703b675914a2 0xbdbb7addc8cdcdacdcbaccccccd7dcccccc07dccc8cc 0x163b57092a832c9ba458a12450970a576914452631023876a134881639704bb5a2 0xcbccd4ddcccd8ddcdc4d4ccccc8ddccccccd0dccb8cc 0x947b6c01a25731a80cbb213c685ac8a1526906859345937bb2085493727a3b1460 0x4dd8dd37d4dddd92dd8d0d8dadddcc9d3ddddccdd4dd 0x195386702a432c9b7546a12540870749a318528971042a36137586803a195bb462 0xbdbbdd9dcccd6ddcdc6dccccccd8dcccccb0ddccb6cc 0x362179504a81765a2b434279805a0b84519682a3b7063a191b234780b396147652 0xcdcbccccccaccbbc4cacccccccc8ccccccc0ccc8cc8c 0x17a946c0b82902a85cb4a130c85bc581692b85b763c29376b70454697a2138a450 0x7dd50d3ad5332d6dbdd3ddddddd6dd62cdd3dcdcddd1 0x1a7546c0b82709a862b421305869cb81a52986b734529376b70c24957ac138a460 0xdadd0d36dddd43d4dddccdbd9dddcddcddd5ddddd491 0x1a4bc97358270ca259b52b3168049386a72b8570634901760b2a54b38ac128436c 0xdacc3d9dc0dd56dddd9dd6addddd9ddcdd5359d9dddd 0x19340675a82709acb236013b284ac821a75bb865a3459376a70c549620c138b469 0x9dcddbddddd55d00ddccb5dddc4ddddcddb6d2d2ddd1 0x1097623ba85709a842b4213c68596c81572b85ab4342957bb70ca0967ac1383460 0x400caddddd9da4ddadc5cbaddc4d2ddddda6d3dddd91 0x1435067ba89704c862b9213c086bca81572b86ab93259376b70c54932ac1385460 0x424da0d6d42d6dddbdcacdaddcdd20dddda3d5dd54d1 0x9a34b60c587401a876b9218c03578ca6572b09ab632598767b0c54132a213894c0 0xd2b3d46dda22d46dadddddad12dd2dddd1dbddddd4dd 0x1963a8b205432475ab67812045a6053a948162791a09324861ab781347605b7382 0x7cccccccc9c8cccccccbbccccc8ccccccc7c0ccccccc 0x5a690b37182901a832b421306857c281579b87b0634c9376a25c9492b5c1a8a460 0x4addadbddddd4d5db5ccddd4dcddc6dc3ddddbddd4dd 0xc734095b182901a8724421bc685a9681a72b865ba742937b02ac54937ac1386450 0x3d065073dddd5addd59bd6dbddddddd0db6bdd3ddd9d 0x7abc065348190a385cb62137b85498c1a327b405634c9276b70956932a1c82ab60 0xd2addddddd225dddd19ddddd946ddd7ddd4d4ddcddd1 0x1978b650a3250a7382b42831cb6a9c8a632b06b54742a156b70c54c07991237468 0x7d9cddddd9ddd3d3ddcddcd4cd4d8dddddaddd0d7dd9 0x1a34892705c34c752a69612045780567a1b89b371a03b2468143796a41805693b2 0xd6addda6cdbdbdd8dcdddddd6d9ddcccdddd09ccccc8 0x1a7906cb58296ac402b42137685bca83592b867043429376027c58b9a1c13aa460 0x4d00dd3dddd6d4ddb56ccddd5d8ddddcdddddd56ddd1 0x736b09c1a42901c8526421a76b589b81a7258675034a9376b20c549320cb388461 0x3d0dc8d8d5ddd40dd59ccdddd14ddddcdd8dbd5ddd9d 0x946a0c3b18210ba86235273c089bcb81a72986754342935692a6540a75c138b460 0x6a7dd0ddddd3dd9557c6dddbdd4dcdddddddddad9dbc 0x1837962a054324a8679a912504760691b547562831034287b31a87a049915863b2 0x8cbccccccbcdcccbcbc7ccccccccccccccc0cccccccc 0x1a34965b082740c26ab9213c0b58c581a76b8695a3402376b72ca4837ac1389460 0xd4ad5d6dddd46427bdc5cdd5dcd8d4ddddd3ddd5d491 0x1079c635a8b704a862b9213cab48c481b526850673209356b70ca4762ac1389410 0xd2d4ad6dd423dddda5ddd5d4ddd8cddd3daddd6add9d 0x372198045a6157896abb6538094a049631873b249802a617ab2611735487950b32 0xbcccccdccca5caccb5cccccccccccccccc5cc0cccccc 0x1734690ba82906a534b4213c685bac81572b8b0537439b72720c54269ac1789360 0xdddc0dd9d5d244dd75ca0daddad2dd8d8dadd4dad4d1 0x1094b235a8c70ca832b4213cab58a581673b860573479326b71a54902ac1b86409 0x9d0d5b02dddd44ddddddddd5dd492d9ddd6ddd5d64dc 0x1a39b6c508296a7802b421306b58c0b9a72586b5734593a6278c94a371c1389460 0x4ddddddddd86477ddd6ccdd4dddd2dbcddd3ddd6d4d1 0x1b9802c6a357c9a8b2442130a859a863072bb651734293c6b708545a79c1389460 0x4ddd5ddddbdd57ddd5ddc6b4ddd5bddcd6ddbdddd1dd 0x103946c2a87403a872b921c7685b4c81572b560bac92b376ba047943a5c1389560 0x3d0d05d645d6d8a8dd6c0daddd9dcdddcdddd936ddd1 0x4a39016b28c90a8571b421306b586a81972b5804737c2349b50c24937ac138a560 0xddddd5ddd5d2577dbddcdadd2ddddddc6d83ddd6dd9a 0x1a3846cb072709a852b9210b6854c5812764b60543c293865742a4937ac138ab60 0xaad5adddd5db97d7ddddcadd9d4dcddccddddd3ddd9a 0x1a39b6c5807c07a86b342130b768c28971ab860543459c76ba0c24327a21389465 0x4ad20bd6dddd64db3dddd5a4d24d2ddd2d82dbdb91dd 0xb3795a60182904a86236218c574ac891ba25b07563c29376320b54b57ac1389460 0x3dd40dddd4d348dda4adc0d4dcd8cdbddd851dcddd9c 0x3821a6450971a9208b49a5420376067134584827b60719385b21a96ab3a6748152 0xbcbc6c8ccccccdbcccccccccccc6cccccc006cc0cccc 0x1b940537a8296ac032b021c4685ac381572b86b193459b76b2369c9a78018ac460 0xddddddcdddd4d4dd776d36dcddd2d4dd3dcd4d4d5ddd 0x9a3406cb582701a532b42130685bc891a76b580b93429376b70c54937ac128a460 0xda1dddaddddd4427bddccdddd54dc69cd1ddd2d5d4d1 0x4a79b603182907a5b264213c6758c891a52b560843429376b50c14937ac128ab60 0xdabd05a645d6d9bbddcd0ddddcddcdd78dd3bddddd9d 0x1a590634bc2905a8b23421306758c891a36bb60843c49576b70825927ac138a460 0xdad8ddadccd6d9d73d8dddbdddddcddccdbdbdddd291 0x168359270a4367298c5a81204597045b21379652b1036b7841386a7158903b64a2 0xccccdcb9dccd9bbadcccccdcdddd8cddccdd0cc4dcdd 0x1a394620b8c70ac532b4213c6859c981572bb8754320a376b90c54967ac1b8a460 0xaddd9dd6d53dd9d7d5d3d0b2dd392dddddd63ddddd91 0x1a3076c8b5270ac862b42135086bc681a72986957340b39ab70c52937ac135a460 0x4ddd5ddddd5b44d5d9dccdd49d4ddd9c48d34ddd84d1 0x9a4b56c0182701a562b20136985bac91573b28754340b376b20c54927ac138a460 0x4ddddda6dd33dd47dd6ccadddd4dd4dcdddddb69dd9a 0x9a37b6c1082701a832b24136085bac81574909b56345937627ac04b07aca289461 0xd4dbddd6d54b28d8ddd3cdd4d14dd6dcdddd32dd9ddd 0x1a395607b8290ca862b4713c0852ac81572b86b543429376b20954937ac138a460 0x4ddc0d66dddd64ddbd6dcab4dc4dddddddd36dcdddd1 0x163b0ac7452507a862b42130a89cac81572b860143429376b20c54537ab138a960 0x6bdddb68d6dd95d5b7ddd78ccd4ddddbddd36d9d8ddd 0x109456cab87907a832b42135786cac81673b860593429376b20c94907ac158a462 0xd2050d3ddd3d44d5dddddabddb4dddddddddbd5da4d1 0x7a3906c5b82c01a862342b361859c981a72b870563452376270c5b94a0c938a461 0x4a0d9da6ddd05dd0d7ddd1ddddd9ddd14db39ddddbdd 0x382197054a616c8b7a5ab492603505483197a9257803b216a86b11764590a48b32 0xcbccdd7dccc9cd7cd4bdccccccdd9c7ccc4d0dcccccc 0x173b6a2084932c45ba66921054a80a4879153a4281098157b237617346693a05b2 0xcbccd6ddcccdbbd5dbddc5ccccdddccccccd90cccccc 0x1058b936a72907ac52b24c3a185bc841a76b560b23127346b20c549870c938146a 0xd4cd8dd9d7d36dd44dd3d6d4dc5d5ddd3dd8bd5d5ddd 0x362179540a81758ba46ab240935704315b863928470a16c5761b88236470b39a52 0xcbdd9dc9cdd781d7ccbdccccccccc8ccdddd09ddddd7 0x9a304651b82401a862b92130c857c681574bb6a593920378b70a24c3a792381460 0xaddda46d9dddd8d7d565dcbdcbddddddddd36ddcddcd 0x4a3726cb589701a832b42130689b9c81a72b068b43459376b70c54937ac125a160 0xda1dd0a64dd65d58bd6ccd5dddd2d0dcd15dddd6dddd 0x17b2a30985432c5ba68a8125409603876149ba1375092468159a782346703bb5a2 0xbd7c5ddbcc5dcdd6d1ddccccccdd7ccccccd0dccbccc 0x7a4b063c582035a842b9213c746ba581672b86019c429376b20c15904ab138a865 0x9d10cbadd843d9ddbdd3da5d9cddd5cd31dd1ddd4dda 0x3a1278540961896ba2435b60247c0ab259674a163801935837a146789480b3b152 0xddbcc28bc9c4dcdccdcddddccccccdd8ccbc0c8ddccc 0x1a485b306c290ca842b2413c685b9c81a73b0625734b9386270955947ac138a410 0xda75ddadddd3577ddd9dd0d09d5ddddddd6db2d6dddd 0x1a47b96538295ca872b2403c6b589180a73b8a0563739c26b2045491751c38a460 0xd7045badddd3d7ddd59dcddddd48dddbdc8d7d1ddd9d 0x5a7046c9382c01a862b4b1302798c391586b86a543520b76b70c2493a7c138a460 0xab1d3d6ddddd6d9dd98dddddddd9ddddd1d3d252ddd1 0x1b97c635a80759a8b264213c085ac081672b8615434b2376270c54907aca381469 0x42d9ad6d9b23d4ddd5d3ddb5dd4dcd9d3dddbd5ddddd 0x9054c6ab783701a85264213c685bc283a19b8605ba4b9376270c549015c138a462 0xd2150dd6ddd644ddd5d3addd7b4dcd9dd1dddddda4dd 0x1a3546c0982409a68259713568cbc841a72b081b63c29376b51a84037acb374a60 0xd7ddd4d6ddd59dd751ddd0dd9ddd2d0ddb93b5dddddd 0x3a21870459619c4b8765438970bc0a386147953278012b56214a9a637490b58a32 0x2ddcdddbcbcdb1bcdddbdddcccdddd6dcccd0ddddccc 0x4a3059cb682971a852b871306b5c9cb1042686a543429376570c24937ac138a810 0xa715a0addddd2d47bd9ddddbdddd24bdd163ddd6dd9d 0x9a640bc5182701c832b92130685bc583a74b850b7347932a270c64961ac128a460 0xdad6ddadddd447ddbdd3cdddd54dd4dcdddbdadd5d9d 0x16784a0923532c76a848a1254097035b69a1b92314025a68314868174a703bb562 0xc6c4dbbdccc4cddcd9ddccccccdddcccccbd0b5cbccc 0x1a7856c0b32b0978a26921306857ac81b325b65143429086b7ac54579ac1389460 0x9dadddd6dad6d443dddccdd4dd4524dc3dbdaddddd7d 0x193047c5b82754a862b41032c85ac8a1072bb675a3c59376b21654037aa1389460 0x99dddddadddd4ad4dd669dbdcbd0dddccdd3bcdcd49d 0x3a12760459819b652a88652b30490453b2763914570298a11a934876a460751b32 0xaa7c4ccccccc7ccbccdcbccccccccc7ccccc0cbccccc 0x9a3b5640182702a863b90136485bc281576b87a943c09b76b709525ca9c138a460 0xadd3a5ad2d3ddd57ddd3dddddcd5c2dccddc13cd22dd 0x1a345962b87906a5b234213c685bc8a1576bb80593429376b70c54907ac138a412 0xda0d8dd9dddd44ddd78dcadd6c4dcdd60db3bd0dd4da 0x3621a9045871ac528b095b370248084531763b7498012764ab6516839491a5ac32 0xcdbcdadddcbdcddcdb8dccdc0ddd9cd0ccddd0ccacdd 0x1a78b6c0542709a832b921346b50ac81562353407b029368b7ac5a9076c1288419 0x98d74d3dda4bddd46d4ccddd9ddddddbdddd3d5d8add 0x1b3456c9a827098562b42136085cac81572b08756342b376b20c54907aca381469 0xdbddd0d6dd3d44d7ddd3d0addd4ddd9d0dd3abdad4d1 0x1a7946c0382704a862b98530bc46ac81542b052763961b72270c54937aa9381860 0xdd5d3da6dadd2dd8a5dddbdcddd9dbdcdd5395dd1dda 0x8a1b4563792401a5c2b52137b8c0c983642b08a563c2537697b4a4c01a0128a965 0xaddda0dddcdddd6d7dd36dddc0dddbdd09dbdddd8dd1 0x195406cb782709a856b42130685ca782c16b860573459326b70c54937a21384bc0 0x9ddddd3dd9ddddddbdaadbadda4d2dda3aa3d4daa19a 0x105967cb38270ac652b4213568a9c861a72b087563429b7ab21c54037ac1389460 0x4dd58d0d0a5d4ddddd8ccbd4dddddddcddd35d5da49d 0x196057cba82709a862b4213b085cac81572b867b43409376a20c545329c1389460 0x4dddd536dd6dd45dbdd6dda4da45dddd3da36ddaddd1 0x371269054a818425ba969a320854045923b758a136038971b7218176a464930b52 0xcbbcdbcccca8bcccccacccccccccccccccccd0cc8ccc 0x1b904635a8240ac862b2713c089ac841a73bb69543957306b20c84927ac1386415 0xd7dddd66ddd3d87dddcdc5bddcd9d0ddddadbbdd6ddd 0x3821a9504761ac6728493720b654046153875672a8021b39431b88a9b396a40752 0xcdacddddcccdc1acdcbdcbccccdddcaccccdd0cccccc 0x1a3906cb582987b502c42c307658c591a76b865b43429376b20a54837ac1389410 0x4da0d0ddddd6d427bd8dd7a4dd4dddd6dbd3d2d1dd9d 0x10c5463ba8290ca852b2713c684a9b85a761860ba3029376b79254107ac138546c 0xd5dcd5ddddd64d477dd3db0ddddd2ddd3ddddddd5d0d 0x1b30c675a82c97a562b42130a869c581072b86b1a3429376b20ca4938ac1385b60 0x4dbda0d6cdd969ddb79d75d49ddddddddd43dddd549d 0x193406cba82b09a862342135086cbc8157268376a0429376b20c54907ac138b459 0x9ddda57ddddd44a777dd5dadda4ddddddddddd6dd4d1 0x147096c5b82704a863b96130a852c381256b89b2a3c20746b70254a375c1389460 0x4dd3ad3add7ddaddb5ddcabdadddcddccddddddddddc 0x1b4706c5a32709a362b92130a85ca581b72c8601434b9376270c54589ac1389460 0x9ddd5866dd3d6d5dad6ddd8ddd4524dd8d986bdadddd 0x1a7489cb362507a832b4213067989c815a2b3605a8459b76b20c54932ac1a78460 0xdddd0daddd6d44dddddc0bdddd49dd7cddddddddd4d1 0x1a39b670582708a562b6213cb859c851a72b567b43409376b20ca4a389c1589460 0x4adddddddadd644dadddc0d4dc42c4ddddd36dddd3a1 0x90365c7b1a270183c2b42a3c685bc196a725b9754342937652a674b81a01389460 0x400d0d0d0d3bd4ddddc30d14dd4dcdcd8dd3cdc19ddd 0x147b36a0c89539a2cb69213c68abc0815a2b86374a259476b70c54938721a85360 0x42dddb46dd269bdd77dad0d0d24dbddddd5ddbdddd91 0x34650a9c182701a862b9213cb85a4581a72b860ba3429c76b70c54537a31254960 0xdddd5dddddddddd7dddddddddd8dddddddddd4dddddd 0x9ab406c7182731a852449132685b28a01765560b734793b6b20c54531aca389460 0xdaddc5ddddd6d8ddd18ddddd5dddcddc3dddd2ddddda 0x1439065ba82907a862b201ac785bac89576b8625434b937630bc540a21c1389460 0xddddcddddd3dddddd5cdc7ddda4dcdddddddd2dddadd 0x1a40b9c5387936a502b021386b57c681972b89b543432c79270c5460baa1389416 0xdaddddddda2ddddd7dd3dddc6dddd48dddddddddddda 0x1cb94637a82407a852b9513b68a7c281a735860b23bc9376a204549027c1385469 0xd5ddd4dddddddd2dddddddddddd9dbdd0dddddddddd1 0x1928a46703538674ba57a210546803b9a6414391b70b1586832a72715a804693b2 0xdd9ddd9bddd57bbddddcddddcd2ddccdccdd09dddd7d 0x1928a46703538674ba57a210546803b9a6414391b70b1586832a72715a804693b2 0xdd9ccd9ccdd5ddbdddddddddcd2dccccd7ddd9dddddd 0x36219a045781bc429a67523b094a0345a186b924370a175878291381646b750b32 0xd66ddd6dcddddddd5cddbddcccd8dc8ccbddd0cdcddd 0x793506cba82c016382b42130685b62c5a79b7809a38b95ca720454162ac1353460 0xddd3d4dddd8ddddddd4d9dad1b4dddddddddd2d7dddd 0x3a1296054871c7852a4962430875073a42564913a801a63c2b19887b6496730b52 0xdbdd8bdddd1ddddddddddcddcddd9dddddddd0bddddd 0x1a394650b82b0a586234283c9157cb8157290b7543c2a376720b54963ac1b8a460 0xddddd9ddddddddddddddd0d0ddd8dddddddddd6ddddc 0x37219a0458616c529a75832b0946079413a8b952670a261887154673158ba30b42 0xdddddbaddddddd49ddddbdcdcddd8dccdbdd90dddddd 0x1054763ba82749b05239213c685ac8a1072b08a5734293a6b70c54967ac138b460 0xddd5dddddddddddddddddbdd9ddd24ddddd6ddddbdd1 0x1098c63ba45905a8c234213c685bc281576b06a47345938670ca94092a1238b560 0xddddddddddddddddd1ddddabddddddddd2dddbcddddd 0x1a64073b582709c86ab9613c085bc381a72b827ba3459276a50c249670c1383469 0xddadd0d6ddd0dd50ddcddddb9dddd4dddddbddddddd1 0x3a129804567159427b89452760380378a2b66531780b27a131a54961a480b54932 0xdaddddddddbddddddddddddcddd6dddddddd0ddddddc 0x7439b601a82501a362b97126b830c8a7514b280b63459376b70c849a2cc2385461 0xd4cdddd3ddd0ddddddc3ddd1da49dddc0d5dddaddd9d 0x163b57092a832c9ba458a12450970a576914452631023876a134881639704bb5a2 0xdddddbddcdcddd9d7c494ddddd8d7dccdcc60dddb8cd 0x163b57092a832c9ba458a12450970a576914452631023876a134881639704bb5a2 0xddddd4dddddddd9dddd9ddddcddd7dcdddddddddd8dd 0x1a34b609582709a852b4213c685b7c89a12b860ba3452376b70c54732ac1389460 0xddddddddddd6545dddddd9dd7dddcdddddddddddd1dd 0x1b704659a82705a8b2692130685cac16352b897b43920376b20c84137cc1589460 0xddddcddddbddddddd5cdddadac4dd4dd3dddd9aadddd 0x381297405a615b297a84962b305a0b8a923731a47808574131964260758b641b32 0xcddccdddcddddd5d4dd5bdcddcd6dddcdbd0ddddddcd 0x362179504a81765a2b434279805a0b84519682a3b7063a191b234780b396147652 0xddcdddddddaddd5d4da5dccdcddd9cdddcddcddcdd8d 0x17a946c0b82902a85cb4a130c85bc581692b85b763c29376b70454697a2138a450 0x7dd504dad5dddddd7ddddddddd4ddd6d3ddddcdcddd1 0x1a8247b6035329b47a8981204576034a56b153b1470892676135827159803a94b2 0xddddddd7cdddbddddddddddddddddddddd9ddddddddd 0xa45c63b712c69a8123921350b68c8a1502b0678a3429376b2c85c907a64385419 0x4dddd5ddddddd1ddd7ddddad9ddddddddbddd5ddd4dd 0x5a690b37182901a832b421306857c281579b87b0634c9376a25c9492b5c1a8a460 0xadddddd6dddd4ddd75d3ddd4dd4dd0dc3ddddbdddddd 0x1978b650a3250a7382b42831cb6a9c8a632b06b54742a156b70c54c07991237468 0xdddcddddddddddd3ddddd0d4cddcddddddddddddddd9 0x1a34892705c34c752a69612045780567a1b89b371a03b2468143796a41805693b2 0xddddd8adddbdb5dddd5ddddd6ddddcdcddddd9cdddd8 0x1a7906cb58296ac402b42137685bca83592b867043429376027c58b9a1c13aa460 0x4ddddddddddddd5ddd63dddd5ddddddcdddddddddddd 0x193406c5a82705a862462130ab54c5a1782b86b093c29376724b8493bac1386510 0xddddd49dd8d4dddd4dddddb5ddd9d0dccddddd5adddc 0x1b9802c6a357c9a8b2442130a859a863072bb651734293c6b708545a79c1389460 0xdddd50dddddddddddcddddbdddd52ddddddddddddddd 0x1a3846cb072709a852b9210b6854c5812764b60543c293865742a4937ac138ab60 0xddd50dd3d5d6dddddddddadd0dddddddcdddddddddd1 0x1a39b6c5807c07a86b342130b768c28971ab860543459c76ba0c24327a21389465 0xd9d3ddddddddd4ddddddddacd24ddddd2dddd9db9ddd 0x165897b2a3c34b528069a1250487036712a82936140ab7463419868041975a53b2 0xddddc8d5cddabdc4d8dcd04ddddc9ccdbddd7ddcdddc 0x1b940537a8296ac032b021c4685ac381572b86b193459b76b2369c9a78018ac460 0xddddd0ddddddddddd7ddddddddd2d4dd3ddddddd5ddd 0x1a3076c8b5270ac862b42135086bc681a72986957340b39ab70c52937ac135a460 0xdddd5ddddd5ddddd99ddddd4ddd9dddcd4dddddd8ddd 0x9a37b6c1082701a832b24136085bac81574909b56345937627ac04b07aca289461 0xdddddddddd3dddddddddddd4dddddddcddddd2dddddd 0x163b0ac7452507a862b42130a89cac81572b860143429376b20c54537ab138a960 0x6dddc868dddddd95ddd9ddddcd4ddddbdddd6ddddddd 0x173b6a2084932c45ba66921054a80a4879153a4281098157b237617346693a05b2 0xddddd6dddddddddddbddddddddd7dddddddddddddddc 0x4a3726cb589701a832b42130689b9c81a72b068b43459376b70c54937ac125a160 0xddddc0dd4dd55dd8ddd90d5dddd2d0dcd15dddd6dddd 0x17b2a30985432c5ba68a8125409603876149ba1375092468159a782346703bb5a2 0xcddcddddcdd4ddd6ddddddddddddddddddddddddbddd 0x7a4b063c582035a842b9213c746ba581672b86019c429376b20c15904ab138a865 0x9d1ddddddddddddddddddddddcd9d5dd31dddddd4dda 0x3a1278540961896ba2435b60247c0ab259674a163801935837a146789480b3b152 0xddbddddddddddd7dddddddddcdddddd8ddbddddddcdd 0x193047c5b82754a862b41032c85ac8a1072bb675a3c59376b21654037aa1389460 0xddddddddddddd8d4ddd69dddcddddddcddddd9ddd4dd 0x3621a9045871ac528b095b370248084531763b7498012764ab6516839491a5ac32 0xc6addaddddbddddd6bdddddc0d6d9cd0ccdddbddaddd 0xb74906c8a52c0857629921360b48c8a1572bb07563429376b20c7493a8c13a8460 0xdddddd3ddddddddddadddddddddddddd5dddddddddd1 0x105967cb38270ac652b4213568a9c861a72b087563429b7ab21c54037ac1389460 0xddd5dddd0dddd4dddddccbddddddddddddddd95daddd 0x3821a9504761ac6728493720b654046153875672a8021b39431b88a9b396a40752 0xdd8dddddcdcdddaddd75dbddccdd9dadcdd9d0dddcdc 0x1b30c675a82c97a562b42130a869c581072b86b1a3429376b20ca4938ac1385b60 0xddddadd6cdd9d4ddddddd5dd9dddddddddddd4dddddd 0x147096c5b82704a863b96130a852c381256b89b2a3c20746b70254a375c1389460 0x4dd3dddddd7ddd5dd5dddaddad6ddddc3dddd9ddddd1 0x4c962a5173080bc9365a736b290586c3b4259245c3485ba778390ca41606a982cb 0xdddddddd0ddddd7dddddd1dddddddddddd8d7ddddddd 0x62a0c74189319472cab4739b6c8a10c7836b8a923c615b29821a006c3947ba0574 0x2ddddddddddddddddddddddddd0dd0ddd1ddd0dd0ddd 0xac673821597896432a3c8b065197b5a196212a83509532a68a427bc5309cb76c8 0xdddcddddddddddddddd1d24dbddbdddddddddd0dddd0 0xac673821597896432a3c8b065197b5a196212a83509532a68a427bc5309cb76c8 0xddddd4ddddddddddddddd2dd1dddddddddddddddddd0 0xa905428b1c68c6154b223cb6a745874b6a15b21c04a925861789cc4a730539692b 0xdddddddd0d3ddd0ddd3ddd1dddddddddddddd3dddddd 0x5c78b036214326c94b819654b807308c54b94721c5283579b79411652a098c3c76 0xadda0bda0da2ada17adddd2ddddd0dddd9ddda0daddd 0x4a7cb3605898953cb123b605794c01b84c6a278693495a78298a6a431b3c26b705 0xddddddddddddddddddd0dd20ddddddddddddd1dddddd 0x5081b643a9c62b17c8a42385b1ca6c53ab015c438a0a924727c31106986285549b 0xd7dddddd0ddddddddddddd7ddddddbddd2d7dddd1ddd 0x6a810b92c73c092847562587390ba32b71c576c3b86a9b8cca53750132861ba249 0xdddd3ddd0d4dddddd4dd4dd5ddddddddd2d1da1dddd6 0xb0c4691837a312ca5746a8cb219739a2b480b9c86517420a836b0603c49a17c5b2 0xddd5ddd50dd8ddd50dddd2ddddd0dddd1ddddddd1dda 0x6c85ab0473930c14957649a85b179b3c14a73b6a010786c557968319a60bca83c4 0xddddb2d2d2ddddd2dddddddd1dddddd0d2ddd52dd2dd 0x6c85ab0473930c14957649a85b179b3c14a73b6a010786c557968319a60bca83c4 0xddddddddddddddddddd1dddd2dddddd0ddddd5dddddd 0x84a1c560327632bc571c507128ab06b7158448b67385723a341c6a042bc639b4a5 0x9d9dd1dddd2dddad10dadd3d9dddddd8d0ddd9dddd9d 0x59086cb13748c6937a4a204536c7327149851457a03ca45898501682a7092c1c26 0xddd6dddd0ddddddddddbb1dddddddddd2d32dbd31ddd 0x40a751c26b827a68953b4a86c375c2453160325b86c4170b7b250a013b8467c94a 0xdddddddd0d9ddd9dd9dddd3dddddddddd2d1dc1ddddd 0xa59208b361402138657649b17a28085ac4b776538ba5b14640967279c38a490b25 0xdccddddddd1dddddd2d2d3cd7dddd1ddd3dddcdddd0d 0x42c0756a13ba761829564370bc15a5491b23c357b10294abb3ac2c541767840386 0xddddddddddddddddddd1dd2dddddd0ddddddd9dddddd 0x918b547c3a4792b8355a0b1c872c3894ba0573241ca17840a41325c839b650a69 0xdd9dddddd36dddddddddddd2dddddd1dddddddddddd0 0x9c3047a156b61b57ac47832b945a690c2ba474ca91a102cb9461c602537b353890 0xdddddddddddd5d5d8dd5d1ddd1dddd0d2dddddddddd7 0x10c8a5b972626c7389a9a8b1357c7345a8b040536b162c5b8623074ca9b14c06a8 0xdd0ddddddd2ddd6dddddd3dd4ddddd1d2dddddddddd0 0x59a687c234cab5417604791ab23cb253647307596029ca4a6375b8c69452809ab 0xddddddddddddddddd8dddddddddddd1d3dddddddddd0 0xa9431057cb6b0c5726827ca43065ba39c1754a6250260937b579413208ba9448ac 0x2ddddddddddddddbddddddddddddd1dddddddddd0ddd 0x5087192cba6b21c0a48647a8592c09ba715ca965b205b864647c81c7b4293806a1 0xddddddddddddddddd2dddd3dddddd1dd3dddddddddd0 0xc48159b6a732a59746bb3ca15096246c3109a9bc40b072613142025a469c8a3b75 0xddd5dddddd7dddddddddddd2ddd8ddd0dddddd1ddddd 0x7351c0b298a5bc9042a97a6218b421ac7348893a5024073585419a5763c98b0b1c 0xddcdddd0ddddddddddddddddddddd1ddd2dddddd0ddd 0x46a50193cb79023b8a73ab0c2457917452cb761b4c45c9a2ab53c03218796a1860 0xddddd8dd0dddddddddddd2dddddddddd2ddddddd1ddd 0x1a5b98347c09b7c45804502b768c06ac1397a1c93218b45753cb99a7260a6815b4 0xdddddddd0ddddddddddd3dddddddddddd2dddddd1ddd
theorem inkColumns (i : Fin 44) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<44)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<44)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 44 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 8 matrix strips i=true := by
  change Fin 44 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10, 13, 12, 14, 16, 15, 17, 19, 18, 20, 21, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
⟨3582863703491088,#[0, 2, 1, 4, 3, 5, 7, 6, 8, 10, 9, 11, 12, 14, 13, 15, 17, 16, 18, 20, 19, 22, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 44 at i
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 8 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 2368) (decoded [7, 193, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2180, 2564, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2180, 2564, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 2368) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P2368
