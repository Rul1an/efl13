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
namespace EFL13M33Three.TenCompact02P1288
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 770, 1288, 3073, 6146]
def xs : Array Nat := #[28, 44, 76, 52, 84, 100, 56, 88, 104, 1168, 1184, 1216, 2192, 2208, 2240, 4240, 4256, 4288, 2320, 2336, 2368, 4368, 4384, 4416, 1552, 1568, 1600, 2576, 2592, 2624, 4624, 4640, 4672, 644, 1156, 2180, 4228, 2308, 4356, 1540, 2564, 4612, 5124, 2184, 4232, 2568, 4616, 112, 1664, 2688, 4736, 5248, 5632]
tenPlans 0x1600a404a0150068003848214110884445012408a04302441120908444212105092409104841480a205081900c406108a0448222094049024421810a08482301140890260128092006802c00e00c805401a013005801c 0x300540090044021010408104042011004800b00540090044021010408104042010c00508240110084041020210086042801200880420208102080430214009004402080c0050024011008404101800a00480220108082030014009004402100c00500240110060028012007 0x1b53072968c90ca486374a13c0576c81a72b815742b59636b59ca40a97c123b420 0x4ddd4dd3dddd2d4cd76cdda0dd3ddd39d5d0dd2b5ddd0dddddddc 0x1a790cb853203c59872b4813c65b68a1902b4150727a9636b78054302a1c53a469 0x4dd5d45dddddd43d661dcddadd4c9d9ddddcbdddad7dddddd4ddc 0x1a3b46c058270c39862b40b13c5896817a2b836570529ca2b7ac44b97a81393460 0xdddd6d5a9dddd5744dd6dc750dddcddddd5dddd5d1dddddda4ddd 0x1a34b6c908240ca9862b9613705ba68175cb8195745c937ab70c54b6201283a4c9 0xddd0da52025ddc4bd31dd37dd7ddddd5dd5d5dd5addcdddd24dd1 0x6a3940b758240c598a137013c65b4c8192ab81a57230a676b745c49025c183b369 0xd1c5dd524dddd5d3ddd6d1ddddd791bdddddbd2ddddd7d4ddd4dc 0x1a7042b53c9b0c5984234513c6786c819b538b97a03a96761a4c50725ac8321460 0xadddddd2d2ddddda66dd2dddddd49ddddd72bdddaddd7dd4dddd8 0x96821b5a7414586723a3c5b478a1a25089707243493716a805931603896ba45b2 0x3dcbdcdddddc9d3acbdbcbccccbd0dbddddcb3c9cbdddd1cccddd 0x16790b54a8290c64837b4317c05a6831952b4105753abc2920a8c624bac1789460 0xdd7dd6a5d76d2d8bc6dc37dddddcdbddd85d3d5da7ddddddd6dd1 0x367409a1c8290c5486ab201b745a648153ab815b723ab676c735a0942c29831460 0xddddc0cdb55dd2d7ddcc9d701dddd95b1dd9dd2dddddd7ddcddd2 0x932518b6a41c3a2b498652340781859724a097c64163970a7b682a356153904b2 0xdcdcbddccd7dcdd6cdcddd75b7dd0d7bd74ccbdb6ccdcddcddcc1 0x5673cb4908270ca9361b4213c05b6981a32b4a85762b8370274c57569ac1839460 0xd1c09ddd088d25dcca5dd1a8dd8c4ad998ddddd2d1d0dddd1dddc 0x56740ac918270c64912b291308ca6c81534b815279ba5376b70c54823ac603a469 0xdddd2d33d2ddd4dd3314a7989d2d5addddddbd4daddd77d2ddddd 0x1a4b067938240c6a927b5013c6989c817a2b8165754a237b094c73502a81bcc615 0x5dc6dd3dddaddddddb936d48dd3d7dd5ad55d959ddddbd8d4dddd 0x5a39017c48240c79861b9213c75b6c815a2b8ab4762ab340b74c59563a0123c960 0xd0d79d4abdad299dd35dd7dddddd71bdadd6dd92a6ddddd4d9ddd 0x365a497b1c2a0c54862b9b13c0546c81732b813976ba937a270c545620c1534a69 0xdd40ddddd98dddadddd28dd417897ddd1d9dddddddd0dddadddd8 0x19ab07c568230ca978267a12065b5c39184b91802452b376b0ac531b2ac7a49470 0xddddcd626b844dd6861c3ddddd2d67ddd7d4dd4588d6ddddddd1c 0x103b47c9682b0c592a7343127659685b792191857c32a6708ba344195ac103045c 0xd0d8ddddad5dd4b446dd5cdddaddddd5d2dddddddcdddbddd4bdd 0x5a4302c198793ca4872b751036c26c81ab50819079254376b3ac5470bac2936814 0xdbdddd920d8ddddbdb1d2ddd1d8dd2dd1d0dddddddd67dddddd0d 0x197046c5a3270ca4362b451360c86581932b31b7a9820672a70c5495a0c1388469 0xdddaddadddd7dcdd4bcd8cd8d9ddddbd4ddbcb98dddd7dddd47d1 0x3a7906c1582701c4862b2813695b68a13b4c4cb5723a9679701854705ac208a469 0xddd5dd5d59d4d5dddc5ddddaddd29dbddd5bdbddadddddddd21dc 0x5a90b6c418290c87462b4513b06865a1782c418b793a0c702b4c5975a6c1389430 0xddbdd2ddd2a3bd73dd62dd7a1d3b7ddd1dd63d836dddddddd5ddd 0x1a9547c068290c5482ab42c376586a81352b8147992b0676cba20590ba8194c473 0xddddc5dddddd7ddd46dd7c3dd3d7d5d0dddd3b53d3ddddddadddd 0x105346c9a8240cba862396137c5bac81732b81b5703a5972b74954905a0183b41c 0xdd4dd2ddd2dddd77d9d26d7dd6ddddb9cd56dddd6ddaddddddddd 0x5479063bac270ca986239b13c058ac85136b817544695272a7bc5410bac8239461 0x41ddddd2ddd7d6d4dad28d70d1d9d63d1d603b4dd36dd7d0ad798 0x1470c569382bac5687232a137609698105c4895b443ab67a27bc0402bcc183946a 0xdcd92d3db2d73cd4d50dddddd03ddddb9d7dda4d51dddddd1d79d 0x5a987632141679482534b207a9613250c890326a64517a1b958a9a0b3847c6372 0xdcbb31ccddcbbddabbc77dddddd7dccdccdccdccdccddddcbdd0d 0x1a94c7b058296ca4852b4013c65ba3817c2b81397952b676bac054702a318c9463 0xdd334d5dddadd44b6addd90dd7dd7d3dd35dd04daddddaddd4a91 0x5a4806cb19270c39862b9013b5c8a681732c4139752ab89a074cb49675c138a460 0x4ddd603dddddbd7bd3cdddbd1ddb563b1d6d0dddadddddddddddd 0x1940b675a8270c69842b2b13c056ac83716b8169704a937ab72c5250b1c1834069 0x9dc52dddd2ddd5dd335c43593dddddd5ddddd5ddaddadddadd4dc 0x5a94b6c108290ca476214b3107626185c32b832972605c7ba70c58193a45b3a964 0xa39a4d33dddddd71bdcd9dd87dd473413ddddd4ddddddd49ddddd 0x5b7346c081290c648a232a130658658193a481b57a32bc79b70c5452a7c813946b 0xbdd0dddddbdaddd746ccdc9d1d2ddddd1bdad0d6dd0dd7d2d4ddd 0x19385c76b4270c298a4b2a13c05b6c8195ab015274389676b70a54029ac153326c 0xdddddbd5bd94dd8bd66ad7dddd2ddddd95dddd23adddd7d2dddd1 0x307956c8a2470ca4812b9b1356486481a35b81a070329c72b7ac5406b9c9531460 0xd1ddddd2d9d25ddddbccd77ddd9da1dd4dd6ddddddd677dd9dddd 0x1073459ca8b90ca3852b2817c65b6b81a3c521b97938c6760bac47025a14239460 0x2040dd7ddddddd37661dd9dd4d2dadddddd54ddd5d3ddb72d4dd1 0x5482673a191897a62b4ac802469153b729602563c316a44897b59108a05ab8572 0xdbd5dddddbbccdb3bdb9dbc3cc0bdddda5dcddc3dddd1ddddcddd 0x1a74b6c508290ca586244b137256ac81932b816739305672b7ac44ab95c1839460 0xddddcd33d2d7d533d4d66d5006ddddd55d793dd3add2ddadad7dc 0x1a7356c0482905a486cb20137c5b6481a5cb81b79239b670b7a9c4925a21833a60 0xddd0ddddbcd7dd9ddd6cdddddd3dddcd5d75c023dddcddddd47d1 0x1b4370c568940ca986b390137a5c6c81732b81a97430265627cb545b92c1839410 0xdbda9dad22d425d7da6dad5d07ddada5dddddd9ddddddddddbadd 0x1a35067948270c548a239013c6b8648a752b81b2929cb675b7ac9410238130c9a5 0xda3d15ddbbbdd2d9d6d4ddd0dddcdd75dba0dcd9a2ddddd0d47dd 0x1a7604c538270ca9862b40135b985c81962b41973b38967627ac54b72ac1a35410 0xaddac03d929dd4d3dd6cdd90003ddd9ddddb05d3dd5dddddd4adc 0x9b534c71a82106a328b44506c79ac681b32981b97952c37047a25a96340c531460 0xd06addaddcb5ddd7dd3dd7dddddd7ddddd6dd1d5ddddddddd6ddd 0x7942c158ab0ca6832b041320a58b509c726818b97436b59627ac548019c1039462 0x4ddaddddaddbd6d4c5ddddd3dbdd7ddddd9d36ddd4767dddaddd1 0x7254c198b30ca5892b0613b6758a063c72b81862723a945b07ac54801ac1635469 0xdd6dd4dad02dddddc444d9d3dd4d949d95bddad3dd7ddddddda51 0x7492c158ba0ca6842913130ab589043c72b8189b723a9656079b54a017c1235864 0x6dddd6ddbdddbdad6d66356ddddd7d5d4dbc3dd8d2bddc4dddd0c 0x7469c1532b0ca6842b5993b6857204bc7138187c50369a5a972c54b0190182c4a6 0xddddda21284d3dbda8a4d5dd2add58da42bddd02d0ddddddd4ddd 0x7936c258b40ca98026131724b58a069c72b8184c273a9056b3ac59871a01235469 0x3dd46ddacdd4bd63cd06d5ddd41d5d5dd4dddadd44bddd061dadd 0x7964c1582b0ca68429531326457bc0937b581a80237a465cb78256901b1c32a069 0xd9d00d2bc8ddd14dbdddd3d4add4da54dd93dadd9ddacdd0dd8a1 0x7954a1c82b0ca68439121306854b26970bc81abc0352c792b58c74061aa1639465 0xda6ddddbd8d3a4d0bd7dddd430d7ddd8db93dd45d0d20ddddd89a 0x74a6c2981b0cb9842056130a8b290693724818b2735ab926570cb40c1ac1638465 0x54cd6da5dddadddaddd4d3dd3d1d7ddd4d935d3dad5d7ddd1dddd 0x1b76542038c70c4985ab4513c6a9a681925b8137429a0370b76c54b75ac2839460 0xdbd6dd32dd8ddddbd31cdd9ddd3cdd2093dd9addd2c1ddd6ddddc 0x14750bc9a82b049756231863705a94ab532c3107a82a5c76204c54198ac1387460 0xd6dd1d3dd9d8d26adccddddad6dddbcddd6bdd8dad2dddd6ddd9b 0x5b493871ac270c948a2b2013c65a6a91753b41b57058b676b7ac54902ac2931468 0x4ddd2ddd32d43d9d66dd8ddd102cd8dd13a03dddddc8dddd20d9d 0x1a7b5c9803270984562b4893c05b6b51932c4107c23a1676b70894b728c135946a 0xadd8ddd35dddd23c686ddd8aadd1dddda5dcddd3a2c0adddd4ddd 0x4c56b812731a85927439b2c36051b2637840342a81a39770a645905ab54b819c2 0x94c5dddd647cd0ac9cdbdccd6ddddddd9d7ddadcc8dadddddc1dd 0x5b4392c1a8740ca9872ba51376c96c81932b819074320676b7ac54b02ac5a39461 0xdbddddd30d84d23b66dddddd1787d2d01dddddd3ddd2ddd0d4ddd 0x1678a3204590395c76249c2a8415062158a4146238b37945907b6a903c18c76ab2 0x7dcdddd8d5bbab5bcddcddbcdbddbddbd7bdb08bddb351ddddddd 0x3a49b6c107270ca9261b931c605b56817a3b847a62395c05b7a104908ac8232469 0x4d4ddbdd5554dddb741c8cd82dcdddd142ddbdddd2dddbddd4dd8 0x1a790cb853203c59872b4813c65b68a1902b4150727a9636b78054302a1c53a469 0x7dd5d45dddddd53b661dcddadd4c9d9ddddcbddda27ddbddd4dd1 0x1a3b46c058270c39862b40b13c5896817a2b836570529ca2b7ac44b97a81393460 0xdddd6d5a9dddd47d4dd6dc750dddddddddadddd5ddd2dddda4dd1 0x17489ba3256092a567b46c2314980527a13819457830467017a4c28b59986b03a2 0xddcc5ddbdb5c3dddcddcbccdcc6daba3d6dbc083cddddddd1cddd 0x1935b6c0a8250ca9862bc01368aba621754b814b60347c9a587c49b257c1239460 0x9dddda3d77d34453dddddd79072d7d4d94dbd4d34dd4bddd5ddd1 0x194570bca8340ca7835b2b13c65865817c3b892072390cb6b1ac54907a81522469 0x974ad4ad7dd4dddd66dd4ddddddd7d2d9232dd2dadd6ddd6a4ddd 0x1b942a7836c70c6984234a13c6586c81752b8b59750a9b7601c242b49ac1538460 0x92dd4d503d5d32dddbddaddddd3ddd5dd5d50d5d430dd0bdddddd 0x1b3506ca74290c84763b40ac5876a6b1589c418b6923bc7372a05490bac1205468 0xdddddd7dddd922d2dddddddd75d1dd89d7d9dd82dd23dd93dd2d1 0x173b546ca8290ca356244316c05ba689257b418762380c70a7bc541a27b1539460 0xdddd1ddd0d837ddddddcd9c8dd8c29b9d579d9db82d8ddbbdd9d9 0x6a3940b758240c598a137013c65b4c8192ab81a57230a676b745c49025c183b369 0xd1c5dd524d8dd5d3ddd6d1dddd8761bddd2dbd2dd2dd7d4ddd4dc 0x6a3940b758240c598a137013c65b4c8192ab81a57230a676b745c49025c183b369 0xd1cddd524d8dddd2ddd6d1dddd8791bddd2dbd9ddddd7d4ddd4dd 0x17345609b8c90ca4862b40136ac59c81572b81b752309679ba7c545a27c1833460 0xddda4dd7bd82d245dbd66dd0d586a6d2dc62dd43d2ddddc9d4dd1 0x17345609b8c90ca4862b40136ac59c81572b81b752309679ba7c545a27c1833460 0xdddaddddbdddd4dddbddddd0d5dddddddc6dddd3d2ddddc9ddddd 0x107b4639a82b0c79862a931ac756ac815b248150726a530b374c54907acb811469 0xd4cdddd0555dd2ddd3d363ddd68dd659956dd99dd2ddddd0ddd0c 0x1073b654a8270ca4862ba623c9589c81532b812079670457ab0c5b930a8123c416 0xdbcddd73dddddadbda446d44d5d1dd544dc9dd9dd2dd7dddadd9c 0x1a6340c958270c64832b9013564c5b8173248162723a9579b7ca54b02ac180a469 0xddb0bdddd98ddd3bd5dd6cdddd8dddd94dd0cddda2dd7ddddddd1 0x1a7042b53c9b0c5984234513c6786c819b538b97a03a96761a4c50725ac8321460 0xaddd2dd2d2ddddd366dd7dddddd492dddd72bddda0dd7d04dddd8 0x3579b6c0a8240c59862b90c3b8716481532a8127323a1670b74c545a97c1239460 0xdd409ddd115db2dcd56dd1dd1ddb91d91d7dd09da2dadbdaddd5c 0x1c34b650a8270c4985324013a65ba58197cb81b7626a9370b4ac542739c183b560 0xdcd0dd7d9d8d2492d4dc6d9ddd8d2d579b5dd0d6a2ddddc7d44d1 0x14c3b650a8270ca9862b9813ca5ba681532b91b764320c70b7ac54672ac1839410 0x4ddd6dd3b54d423d8d5dddddd5d99d50dddd5d43ddd2dbddd4d99 0x96821b5a7414586723a3c5b478a1a25089707243493716a805931603896ba45b2 0x32ccdcdd2ddc9d3adbdbcbcccc2d0dbd6dddc3c9cbdddd1cccddd 0x16790b54a8290c64837b4317c05a6831952b4105753abc2920a8c624bac1789460 0xdd7d86a5d78d228dc6dd37dddddcdbddd85ddd5da7ddddddd6ddd 0x1a74b0c853240ca652b992130658a6c1532b819764709c58ba79546b23c13a8410 0x9b6ddd709daddd3d3ac2dd8dddcd909dd57dddda237dadddd47dd 0x173506b9ac290c34862b4b13c0586c81752b8092725a9677b1ac54032ac1538460 0x4ddddda5d3ddd2474b6d8d9dd7dddddd4dddbd45a2da7dddd4d3d 0x1a7406c938273ca0852b4b13069865820ca98a5734629c39b72c1417ba81a35460 0xdd5d1ddd09ddb44ddbcddddd3dd2dd590dcddd46ddd2ddddd45dd 0x6a79b20518c43c5a872b0b13c6594681952b8150643a0c76b79c5497bac183a360 0x7dddddddd08d3d3ddddcddda190cd2dd1d043ddddd22dd4dd4ddd 0x6a79b20518c43c5a872b0b13c6594681952b8150643a0c76b79c5497bac183a360 0xddddddddd08dddddddd2dddd1d8cd2ddad74dddddd22dd4dddddd 0x16740ac9b8270c54a62b90c31ba4268453cb89376b2a1376270c5897b0c1034569 0xdddd9d33dd5dda5b33ddad58ad815a3493ddd945dd2ddd8d1ddd4 0x1479b530a82b0ca976459516c7a8a681532c8103442c937a27bc34b965819ac260 0xdd6dddd3dddddd6dd3ddddd8ddddddddd76dddddd02ddd8dbd7dd 0x173640b5a8240ca9825b9213c65b56814c2b81497250b376b74c53092a1c876490 0x7dd69dcddd8ddad7d31ddddd7d8da0b9dddddd9dadc07d3daddd1 0x1475b6c908270c5986ab9813605b6c41a523419b7803267257acb4b35ac1289460 0xdabd9dddd24822dcdddcd7a08dddadddddddd39d3ddd77ddd4d31 0x1c90b652a8470c5a642b4b130659a68c732b8139742a0379b7c25814bac1539460 0xdc951d33d58dd27d33d6d570d08dd030d34ddddddd2a7d8dddddd 0x1b740632a8970c6985244013c658ac16953b82b7649ab270b7ac54175a813c9460 0xddcdd052d3583ddddd22dd2d80d29d3d9b5d30dd539ad8ddbdddd 0x14b69052a7304872635a3c657a980572698a1497334820aa1869b031b8b5494672 0xbdccdcd9ddd8cddacbbcccccccd2dd5229dcc8cccdddd10cccd1b 0x14b69052a7304872635a3c657a980572698a1497334820aa1869b031b8b5494672 0xddbcdcd9dddbcddadddddddcccd2dd5229ddd8cccdddd10cccd1d 0x19ab07c568230ca978267a12065b5c39184b91802452b376b0ac531b2ac7a49470 0xdddddd626b8444d68d1c3ddddd2d674dd7d4dd4584d6dd3dddd1d 0x1b2857493060652978433c8a25790a51b7841637a3b46970284bca965801635ab2 0xddaadd2dd2bccdaa0cd9dc99cbd1dd499dddccdbcdd4d2dd1cdd1 0x1a74b6c938270c59862b4b136208a68951cb81573a309272b74c54a7b0c13a5469 0xdddd4d30dd0ddcddddd2dd50dd3950599d6dc0a3dd1dddddd1dad 0x1470bca938274c508a2b9a1306c83c86052b91b566280379b74a54175cc1239460 0xddd41d5dbd5dd286d3dad67d6addddd5d8d6ad6dad2ddbddd7ddd 0x105b46c9a82b0c6985239813745a68ab732c914a723b5c70874c569a51c123b460 0xd0401030adddd273d6cddd7ad7dd4bddd45d3dddd2dd0dddd6b91 0x197046c5a3270ca4362b451360c86581932b31b7a9820672a70c5495a0c1388469 0xdbd5ddadbdd7dcdd4dcd87d8d9ddddbd4ddb8d98dbd27bddd47d1 0x3a7906c1582701c4862b2813695b68a13b4c4cb5723a9679701854705ac208a469 0xd0dddd5dddd4ddddddddddddddd29dddddddddddadddddddddddc 0x1a5306c9b82406a9852b2193765ba681734b82b074325c75a70c149620c183a069 0xd0dd9ad3bd84d23ddccddc79d78dddc99d54ddd3dddddd4ddddad 0x1a593c64b8290c8b462748037b5c61a8932b41b7369a5c702748551a2cc1389460 0xd0dd10d3b5dd72d3ddd2cddad0d7d9d7dddd3dbda6db0ddddd9ad 0x9c7406b1a8275cb486214b936251a681932c8107623a147507ac94c72a8cb39460 0xdddbd5300d5ddd3ddddddbddd58dddd5dddd35b3dd9a50ddddd9d 0x1a9547c068290c5482ab42c376586a81352b8147992b0676cba20590ba8194c473 0xddddd5dd33dd74db4ddd7c3dd3d7d530d37d3b53d3dbddddaddd1 0x1a9547c068290c5482ab42c376586a81352b8147992b0676cba20590ba8194c473 0xddddd5dd33dd7ddb4ddd7d3dd3d1d530d37ddb53dddbddddadddd 0x105346c9a8240cba862396137c5bac81732b81b5703a5972b74954905a0183b41c 0xdd4dd2dddd8dd2ddddd66dddd68dddb9cd56dddd6ddaddddddddd 0x1a7046c958274c59860bc213609ba681532b81b7603abc72b7ac54975ac3211460 0xd4ddd430dd8d29dd4dd2dd99dd8d0d09ddd4399dadddddddd4add 0x5a987632141679482534b207a9613250c890326a64517a1b958a9a0b3847c6372 0xd8bb31dcdddbb8cdbcdb7dddddd7dccdc8dccdccdccddddcbdd04 0x109b76c5a3270c54892b25139bca6c81734b8120793406b0a72c56ba54c8211469 0xddd52d93a204043dd5dd8d5ddd8ddbdd4d3d74d3ddd47dd0dddd8 0x1a94c7b058296ca4852b4013c65ba3817c2b81397952b676bac054702a318c9463 0xdd30dd5dddadd24d6dddd90dd58dddbdd35ddd4dddd2daddd4a91 0x1940b675a8270c69842b2b13c056ac83716b8169704a937ab72c5250b1c1834069 0x9dc52dddd28dd5dcdd5d43d93d8dddd5dd4dd5dddd4ddddadd4dc 0x314b6079a8270c91862b68a3c4505c81732b4a9072b50376b74c53502ac1a89416 0xd1c9adad6d5da2dc8dacd49ddd9ddddd1d6dd51852bd6bd4dd9dc 0x9b540671a8270c34852bc01396546491732b98527a2856c0b712c4c3ba9ca34160 0xcbddd03ddd88a2dad6dd5ddd10ddddd1dddd70adda28dbdddddd9 0x5a94b6c108290ca476214b3107626185c32b832972605c7ba70c58193a45b3a964 0xd39add3ddd8ddd7dbd3d9dd87d85cd413ddddddddddddd4bddddd 0x9a1b40c8362c03a1462b4513798b69835a2b8a9475b2c376b74c91802a0ca39465 0xddd0dd1ddd61d2776a1ddc58d5d7d0cd1dd0dd5d6dd2d71dd1ddd 0x9a1b40c8362c03a1462b4513798b69835a2b8a9475b2c376b74c91802a0ca39465 0xddd0dd1dddaddddd6ddddc78d7d7d0ddddd5dd5d6dd2db1dddddd 0x19385c76b4270c298a4b2a13c05b6c8195ab015274389676b70a54029ac153326c 0xdddddbd4bd44dd4ddddad7dddd8ddddd95dddd23d4d8d7d2dddd1 0x1073459ca8b90ca3852b2817c65b6b81a3c521b97938c6760bac47025a14239460 0x2040dd7ddddddd376d1dd9dd4d24a5ddd4554ddd5d3ddb72d4ddd 0x197a5c04382740a9862b2863c05b6981a5cbc15234381276b70a57942ac153a469 0xd6dddb35bdd7cdd3db6dd0dddd210db495ddbdd3d4d0db96d70dd 0x197a5c04382740a9862b2863c05b6981a5cbc15234381276b70a57942ac153a469 0xd6dddb3dddd7cddddbddd0dddd21add495dd0dddd4dddb96d77dd 0x10c3b695a8270ca9862b98c34a5658a1432b4169703256727b4c507cbac1389460 0xdbdd9dddd5ddd23bdad66d4dd4d1dddddddd9b93ddd2db0dddddd 0x1a36b9c05829ac6085234b1356c85c21986b8107443a097687bc5497bac123a460 0xdddddd3d5ddddd4ddd2dddddddddddd7ddd4dddd5d2dddddbdad1 0x1a3456b80c246ca9852b9b1306785c017a2b8130947236b2b7ac54956ac1a38410 0x95ddcdd65373d29ddddddd7087dd96ddd30d7997dd02ddcdd48dd 0x72a64513981a32c68b59c30248a18536047028b6ba547919a376790b42ac31852 0xb6cddddb64bc4b95c7dcdcdcdd5d645bdddbc1cddbd5dd7dd0ddd 0x176340c8a9240ca9762b9b1a02c8ac18732b845972305676b73c549a21c1538460 0x5d4d9bd0555555dd9b6ddddd8dddd05dd56dbd93ad3dddddd48d1 0xa5378429161948ba6236c23507413427a8b0298a16459a79065cb30c8153a4b72 0xdbcdddddd5bcc8bdbd9cddcdd7dd0dddbd6ddcbdcddddd1ddb6dd 0x7492c158ba0ca6842913130ab589043c72b8189b723a9656079b54a017c1235864 0xddddddddddddbdddcddb356ddddddd5d4d6cddd8d2bddc4dddd0d 0x73291c564abc6385a91285042169197c5a43487c023a7c690b3a64618037289c25 0x80db0d00d8ad48adddddddddbb7bb8d6dab15d5dbdbab0d1dbbdd 0x39b758ca26101b6a5c82637c18ba08239ac7a581932b90c96b71406a7b732515c8 0x45414044494445625d44d44d59244dc4d4cd44d44d14dd0dddd44 0x39b758ca26101b6a5c82637c18ba08239ac7a581932b90c96b71406a7b732515c8 0xdd5dd044d94d44dd0ddddd4d5924ddc4dd4dddd44d14dd0dddd4d 0x39b758ca26101b6a5c82637c18ba08239ac7a581932b90c96b71406a7b732515c8 0xd551d0ddd4d4d56d0ddddd4d4924ddc4ddcdd4dddd24dd0dddd4d 0x4b78923ca6029b3c5187c7168435264ab3154365a5b728c0ab97894c176283591b 0xd1d600d8a0d100dad008dddda0d801d5c615dddd01d00dd0d2d40 0x4b78923ca6029b3c5187c7168435264ab3154365a5b728c0ab97894c176283591b 0xd1d0d0ddadd10dddddd0ddddadd8dddcd605ddddd1dd0dd0d2d4d 0x865a3b974c04c6290b7321b37c594073861982c0b165c9a5408c6284b196132357 0x2ddd0ada47d11aa3ddd0bddaabaa82979dd1d71d5d7daaaaaa0aa 0xc79b8654a01286a59741ac69b0842071654b7149a42b9c18a2b3cc076a12856789 0xdd30dd333d333d033d5cdd3d33d1dd5d53dd235dbdd30d3dd3b33 0xb30c79645284526c73909b2618a04b32a786079634a9c53508ba2b4c83275c61a9 0xd711d00ddda18d1d115810acdad1d1d11d11a11a1d18d0dd1dd4d 0x9c57a16038b38b275c06798b2a160ca962316c13593517b8260357cba4b918a57c 0x54444d244144442d424d4d4ad4dd44ddd1d4d0dd440584d02ddd4 0xc8b496a257329b5a31740a6375b43875ac16c8695b274304c1295b8c19386462ba 0x1d8d0d99dd1417d9dd1dd2ddd0000d2d61dadad1ddd000000000 0x8a4736c1b09c5941ba079105248bc8ba6713b485397c5a630ac78946158b379264 0xd32200dd3dd05d2d22dd2dd2d6d266d5ddadd11ddd2d3ddd2dcdd 0xc17b0592a4692754ba614c67352019ac0b6343698c731ba26809b15a404cb79725 0x888281dd0dd7dd87dddd58dd80a853d23dad82d83dd8d8dddd0dd 0xc17b0592a4692754ba614c67352019ac0b6343698c731ba26809b15a404cb79725 0xddd2d1dddddddddddd2d5ddd8dd885ddddddd3dddd8d88ddddddd 0x1c5097a4b26a24396c07856b9347a40176bc7cb135cb2a032416857042a689c935 0x8d938ddd88ddb82d9dddddd9dd013dd096dddd5dbddddaddd018d 0xabc87940126529c8b60792a36780506ab817b13ca518963ca70b2259783519b6ac 0xcdd24dc4dcd31ddd2dd4d4d4d43ddd3013454dd1d414c4d04d4d4 0xabc87940126529c8b60792a36780506ab817b13ca518963ca70b2259783519b6ac 0xddddddddd4d33ddd2dd4d4ddd4ddddd01365ddd1dd1dc4d04ddd3 0x4b832176ac3a186b954c75b682137895402452c60ca2b67431ca0a548b326c817 0xd5d7dd6d92add08ddd9dd956ddd6d5dddb991ddc99da3d0d1dddd 0x2645c39b18a3b0694c85520b849c310a7c694876a2593b86a514c3bc1202584960 0xd7d11dd87778ddda7ddd0d7da7d87d7b9017dd7dd70dda0d137dd 0x2645c39b18a3b0694c85520b849c310a7c694876a2593b86a514c3bc1202584960 0xd0ddddd87ad8dddddddd0d7da7da7d9b9717dd7dd7ddda0d137dd 0xbc35418607a0a7c91453586a739460bc8714bc920839a5747365206ba5bac141c8 0x2dd2209dd29ddddddcd1d2d928b251d2d1412981ddddddddddd2d 0x152c640938b3b0c698249628b1a4a0563814538299a4b3810c7ba5423cabc75906 0xd7d77ddd77addcc0ddd027d57dd7d47dd7dd76d7d2711dd20dcdd 0x152c640938b3b0c698249628b1a4a0563814538299a4b3810c7ba5423cabc75906 0xdddc0dd7ddddddcdddd02dddddd7ddddd7dda6dad2711dd7ddddd 0x604b1832759c31b7245956241978c8b97206025a8965c37c31605b8a470c1849b2 0xad18adaacadd0dbd1d3daddaddb1dd3a7d4addad4addd30a6bdad 0x893b7a62514ab76c2394c14b5763a58714963648c19ab8c342759cab18659b37c2 0xcdd5000d00000dcdd080002d218dd002d2dd0212d00dd00d000ad 0x80523bca47913a90547b28764ba34b7a168c6c753482c5a38a125096b23c6721b0 0x5ddddd5ddcddd9dddd5ddd1ddd9d9bdddddd1d0ddddddd019dddd 0xb5c807294a1a318564708976b24c659a71b2b25c7491a621ab80308c74653825c9 0xddc3dd433ddd043d3d3dcdd934dddd3d2d4d3dc9dd31db01ddd3d 0xb5c807294a1a318564708976b24c659a71b2b25c7491a621ab80308c74653825c9 0xdd03dddd0d3ddd3d3dddddd9dddddddddd4dddcddd31db0cddddd 0x813c6245ab04a03b7651c87a5b3645021b6815a3948c02a18673c03cb62a794c75 0x9d9d7d9999ddddbdbddd99dd2d92d2ddd76d9d99c99b1ddd80dd4 0x29145378cb6786b03a94c214b6359075362b3c8b526479895b61820c4a17c98340 0xdd0dcdadaddd4ddddd1daddd5addddddddadddddaa1ddd0dddadd 0x89a0251b364c369720416b415820c0b9158783a456b5ca3092c4ac846363a2910b 0xaddd4dadcddddd7ddaa0dddb2ddddd1d72dd1d7d51778d70d7d77 0x2a47183b65c6109cb48a827341c96297acb084953a6c40b56b702208ca79831a94 0xddd5ddd5d355dbda0dd293d17d3ddddbdbd13dddd3dd5d0d6211d 0x2a47183b65c6109cb48a827341c96297acb084953a6c40b56b702208ca79831a94 0xdddd5dddd55ddddd5ddd93dd7ddddddbcddd1dddd3dd5d0d6211d 0xa093bc627142c17b5304b95674c104a21357c745a09a2631942530a3cbc7b6b659 0x8d8dd888dd058ddd16d686ddd8688d62dddd8888dd8a18dd80d88 0xc9a67b35481b91548a02374ca856410576bc9a2bc86cb307316950c9b49416a537 0xdd2ddd26dddd2d8dd3d12ddd87dd8dd5d8ddd2ddddad1dddd01dd 0xa51069c7b84209475b1c9ac1846b2a648cb785613b927052c840aa071b95632469 0x5ddddd3dd1dddddddd0d33ddd0d3ddcd7dbdd2ddd13d3d0ddaddd 0xa51069c7b84209475b1c9ac1846b2a648cb785613b927052c840aa071b95632469 0xdddddd3dddddddddddda3dddd8ddddddddddd2ddd1dddd0dddddd 0x69a8b3274c71b6a2c83c038a4127b643a8043965017c9a714c9206bc89a8b2b36 0xddddbddd551ddd5ddddd5d25255dddd2ddc55252d5555157d0ddd 0x9a68bc41720386c72a1bc98b6207013b729a243bc09637aa9682508157438cacb6 0xdddd4dddd55545ddddd4d45ddddcdddddddddddddddddd01ddddd 0x9a68bc41720386c72a1bc98b6207013b729a243bc09637aa9682508157438cacb6 0xdddd1dddddddddddddddd4dddddddddddddddd0ddddddd0dddddd 0x97085634cba48ac06537c613ab5874a9653b92134b70a8341795c8bc259ac70486 0x2122181122d12dbd22ddd0d8d2d922ddd156d2b62dd0d1dd1dd02 0x794068bc215c65243b98573682b18cb73091b946351984021ac370c59657486b42 0x4dddd020dddaad0ddd4ada3daaddd0adddadaad1ddaaa1ddd0add 0x86a437125b0c315ba06702a5879bc8926b1473b9529b0c60ac846c76358351a132 0xd3ddddddddddddddddd19ddd2ddd7d49dddd1d2ddddddd40ddd4d 0x74589261bac9bc362a85a75c83b19617c4234b1637ab2c894385a5c43b97281a56 0xdddd60ddddd00d3dddddddd1ddd8d2ddd1ddd1dddddd00d9d0dd9 0x5107c4963a26709c4ba3cb70a543a5b13694386252b04613a9765c50787149c21b 0xdd8ddddd8a8d22ddadddbddd2ddd8d9dc4ddbddd82a8dddd1dd0d 0x7ac592813b965a47328302b5a6c9b185c078736a3917c66c528a0a1bc9b724365 0xd4ddd0ddddddddddddddd2d4dddd4dd6dddddddd1d41ddddddd49 0x8c927a16b040b3ac64917862b93a0c42168a1b7c484b0955016798ac932a3774c2 0xddddd0dddddddddddddd3d5d2ddd1dddddd3dddddddd5dddddddd 0xb1c8730659482ac769406b0a3c2938b719a51625759a3b21028c9b85ac7382c1a6 0xddddd4ddd3dd0d9dddddddddd1d7ddddddddd6ddd5ddd0ddd4ddd 0xc38795b246a4196a2b73257896ab357a4cb6c0182b4130a3c246956c87a97389b5 0xdd8dddddddddddddddddddddddd9ddddddddddddddd1dd0dddddd 0x31ba2c96758a0c9825b6c97b538651387a26b472353a6c86907a21cab48bc04159 0xdddd41dd2d1dd2dd0dd1d9dd07dd44d6dddddddddd040dddd10d4 0xa13c740296b2498b73c0c7ba3649019278b6a684206943cc12875a19b4bc80a631 0xddd15d8ddddddddddddd3dddddddddddddddd2ddd0dddd5dddddd 0xac6580b794198405c276325860749124ac57c38b19264a7741c6a9a31558c30862 0xdddddddd3dddddddddddddddddddd0dddddddddddbddd1ddd9ddd 0x81a350b6c79670b94a5c580ac7b3bc628391ac95631268981b2570756393cba120 0xdddddddddddddddd7ddd42dd4dddddd4ddd4dd312dd2dd0d1d4ad 0x85b406397ac6c025ba9478a42cb9589a62349c7363c465b82b70a04965587bca32 0xdddddd2ddddd3ddd0ddddddd1ddd11ddddddddddd3dddd0ddd11d 0x96354a78210a7023c46509825741ac51649816bc8790a36891c04206433ab575c2 0xdddddd2ddbdddddddddddddd1dddddddddddddddddddd1dddad0d 0x17502a896c4c48a065939201486ac163208a37b4a496c5823895bc1075a7b14372 0xddddddddddddddddddd1d3ddd2ddddddddddddddddddddddd0ddd 0xa4c265138b76301784c27ab0c53148ba6210386c5c52079314a620742bb87a635c 0xdddddddd0dddddddddddddddddddddddddddddddddd2d1ddd9ddd 0x847659a2c13a84c5b696b5a1209c01239b592361bc83a26943800a84bc4575186 0xdddddddddddddddddddddd3d2ddddddddddddddd1ddddd0dddddd
theorem inkColumns (i : Fin 53) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[45]! = planes plans 45
    rw [planes_of_ink inkPin (by decide : 45<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[46]! = planes plans 46
    rw [planes_of_ink inkPin (by decide : 46<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[47]! = planes plans 47
    rw [planes_of_ink inkPin (by decide : 47<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[48]! = planes plans 48
    rw [planes_of_ink inkPin (by decide : 48<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[49]! = planes plans 49
    rw [planes_of_ink inkPin (by decide : 49<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[50]! = planes plans 50
    rw [planes_of_ink inkPin (by decide : 50<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[51]! = planes plans 51
    rw [planes_of_ink inkPin (by decide : 51<53)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[52]! = planes plans 52
    rw [planes_of_ink inkPin (by decide : 52<53)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 53 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 8 matrix strips i=true := by
  change Fin 53 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863687823888,#[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 26, 25, 27, 29, 28, 30, 32, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 8, 7, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 20, 22, 21, 23, 25, 24, 26, 28, 27, 29, 31, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 8 6 matrix strips ops i := by
  change Fin 53 at i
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
theorem physical : Sol 4 (insert (line 1288) (decoded [7, 385, 770, 3073, 6146])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1540, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5632]) := by
  rw [← show decoded xs.toList=decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1540, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 1288) (decoded [7, 385, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact02P1288
