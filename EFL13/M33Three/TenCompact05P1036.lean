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
namespace EFL13M33Three.TenCompact05P1036
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 769, 1036, 1538, 3073, 6146]
def xs : Array Nat := #[2068, 2084, 2116, 2180, 4116, 4132, 4164, 4228, 1296, 1312, 1344, 1408, 2320, 2336, 2368, 2432, 4368, 4384, 4416, 4480, 2576, 2592, 2624, 2688, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 2308, 4356, 2564, 4612, 2312, 4360, 2568, 4616, 5376]
tenPlans 0x150090428222109089022812208904a40510284141094049024412105402901440a108c045022411104c025012409102c01500a4051084241120490144422111048814 0x300540090044021010408104042011004800b00540090044021010408104042010c0450024011008404102060c0450024011008404102040c0050024011008404102040c0050024011008404102040c0050024011008404101800a004802201080600280120088028012007 0x94730ac5182b3ca087242a716939c8165a2451076638b9542b7c354907ac2a3461 0xdd5ddb48d0dcd0db6d016ddbddd51ddddddbddddd 0x107356c9a82b0c49672392738654c8b5360b5187a138ba69a074c540271cb23460 0xda2d8dddcddcdddbdd8d5dbd9d95d22d6d4cbaddd 0x147506c9382b0c796824a9130754c856b32b81063435a9681270c549b2aca03467 0xdb2ddd3dcd6cddd79d95ddbdd7add2dd7ddcaddda 0x1a7350c9b84b0c7986252093576968b53a841b57a120a43c6a72c54937ac183410 0xdd3d2dadddddd6dcddd0dddd2d4d6d41dd2d9493d 0x1a24065938c70ca3862b4239c059c8b1736a3701571549820b14c54926aca23b60 0xb7ddddd8bbdddd25dadd6bdd7dd8db2dddd7894dd 0x1a7806c93b2b0ca9852329437614c8ba962b5107a13859670274c54a296bc734c0 0xd3d36d6870acdddddddd5d65dddddd3d6b4dda48d 0xca730819b42b061987239543c614c5a236ba710c2238a9676b701c49250c503468 0x5bddd6ddd0ddad81d15add8d9d98d5dddd4d5ddd5 0x647052b9a8cb0ca9852497130654c85ab66a321b842809376b7c15497cac173460 0xdd211dddd13ddd21dd0105030d935dad2d2d1ad71 0x1a5b46c938290c57862424136753c8b176295a076a30b9872b10c54917ac23846b 0xb7a0dd47ddd074dd9ddbddddddd8a14ddd0ddd4dd 0x167850c9342b0ca53627a71302c4c8b156265a139463b9877b92c14812a085c760 0x832ddddbdddd9ddb9083dd0dadddddd07dadd9dd8 0x6a78b1503c9b0c1489239043c684c521a629351ba70a59386b0ac24971ac273460 0xd3addd3dd41ddbd2dd58d28d8ddd52dd6d1d21a7d 0x1a75b690384b0c698523291347c3c851ba206a71b73459082b14c5ca0716239406 0xdddd77a8da6d0c69d69dd2ddddd8ad04dbdd8d4dd 0x3a7b4c09182b0864172c20c9763958ba4623a1546b38a9716071a54928ccb53b60 0xd10556cdc4dd65cdd5d1adcdddda7cd71dddd9dd7 0x10734659a8cb0ca9862329c36a1498b13625170ba135b0672b7ac049c0ac238465 0xda5ddddbd4d50dd5dadd026ddd586d56d4dd2d9dd 0x90714635ac2b0ca48721291c7634c8b156236a0759507b830b1a754921cc839460 0xda5bdd6dd4dddd83dadddddddd36dddda4dd8d4dd 0x543b0276a81b0ca98326a19c273968bc7423458a64385b7c6a17b50c91ab194460 0xdd7ddd4dc9cd6d2dc10dd0d7ddd4d1dd7d29dd7d1 0x17a3492058b90ca4652b2b13c6a4c8b9762a81079738b9500b1c654917ac2a7463 0xd575d60d74dc0cdddd8d56dd3dd85ddd64cd0d4dd 0x9a7346b508c10c5a8627b403c959c458a12b0716a83ab967107c254927acb13460 0xdd21d1d8dd6d2d6d2d4d62dd55b8d2dd74d2ddadb 0x743b0a195c2b0ca95623961c0284c8ba7620873a573549686b1435492ac0183c60 0x652dd6ddddaddd81dd85dbd89d98c1dd7dddcd4d1 0x1478b6c9532a0c598724b9135261c8953a24b607a738a9640a1bc514276c0439b8 0xd725da43d0dddd6dd0ddddddd5db6d35dddd05bdd 0x8a735421963829cb145296154a0791b641a683b5b2058a4368247a07989375b21 0xcc6c4c5bdcdcc35cb7cddcd4cda6dcdc4cdccdc7d 0x3a7106c9b82b0c69852424137699c8ba53250b376438ab57207ac14169ac173460 0x450ddd4870dcdd6dd6ddad5dddd8ddd0dddcddad1 0x1734b6c05a265c49832b2013a9c9c80b742b5167aa6509377412c5291b4867c4a0 0x8d7ddad87bdd9d63ddd0a8ddddd838bdd9ddadd8d 0x19534607a8b70ca4862b2063c854c8ba732b51876735b081290a5c4917ac2b3369 0x9ddadd3dc4dcdc6dd9dd62dddad5ddbd0d6d2ddd6 0x9a7846103b2b1c5a08232513c989c856b4643a0710b2a9377b12c549a68c153460 0x53dd2d3bc4dc0cd50da068ddd64ddd4dddddddddd 0x1740563ba82b0ca586292413c05968b57a2b51368908bc377204c14926ac793460 0x7d7a3d3ddd6cd4d3dddddddddaddd4adacd3bd4d7 0x197856a0b3cb0ca489262413c6a9c86b342b3a5767980b345290c141207c173468 0x473d54dd7ddd05dadadd52dd0dd3d1ddddd2d6dd9 0x5673b2c9a8190ca4862b2a10b734685abc297506b730598c6b1ac34901ac138467 0xd7d0ddd8d40cdddd9dddddddddd7d1ddd420dd4d1 0x573b4ac908290cb4872320135844c8a1566132a7920579a86b90c54b271ca3086b 0xb3dda668d1ad63dd9bda761dd618d6d58dddd3dda 0x50b34c6918270ca6812b2619c8a9c81a76205784a73b0968a4b235297b05c03461 0x37d1cd0d44ddd4ddadd4dddd7ddd11dd6dd7d9ddd 0xca38b765042b06841723921c76514a8c765ba93702c0a93738106549250b1a3468 0xdd2dddd4d1dddbdd5daddddd964a9dcd2bdd19ddd 0x89b064753c2b0c5916742643a704c531a681ba53772319ba6b2ac84980cc290461 0x9b7ddbdd3ddaddd71093d01dad9dad1ddda7ddad2 0x5a70b4c631280ca9732424130569c681b32a3b8767580936b210c5492a1ca904ab 0xddb8dd41dbdddd487a6d1dddddddb1dd598dd4ddd 0x3476b950a82b0c8479262710c639cab15443081ba53209676b718c4921aca53460 0xdd51286dc19cdcdd18ad1dd5dddddddd7d18dd17a 0x3a78b690c1470ca9524b24130989c84a13602137543809721b72c57b68a5c63960 0xad1dddbdbbaddb6ddd85dbd2d6dc16dd4d2dddd6d 0x1a7046b9382b0c9487262613c044a915b32b518795680c3702a1c84927acba3560 0xadd3d86daddc9d7d5ad85dd5ddd3dd3d6cdd99dd6 0x1478b6c0a3290ca5867b2a1307c5c94a3124b107606859377b1ac8592a12493460 0xdd3dddb8db6ddb6dddd86dddd243cd3bd963ddd26 0x1a3546c908240ca9762b2063b759cb58742481a76730b1982a10854960ac25346c 0xd7ddddd7bddc7d6ddad585ddbdc8dd3b1ddd9a9db 0x3a7546c9082b0c14762524536799c851466b8a370730a2b8921ac54b01acb83564 0x17dd2dd1dddddddd1d8dddbd51d8adddddddb1ad5 0x34b761a298157cb3482294a670019b8a624a56180893a56235817097451b62743 0x3cac646cddccc7cccc93dbcc5cdaddcccdcccadd4 0x19784605a3cb0ca486252053c719c81b5a2a5137b13809672970c54967ac2a3468 0xdddd33dd7d6dd46dbd4d646ddd4d6daddbbb29ddd 0xa46527913831297ba852b41950068a3b7a3519480183b724ba965028366247541 0xbbcccc5c4cccc5cc96ccccc7cc7ccccccbcccccca 0x1a534069b82b0c69a72324037659c6413b285a176185a9b72b7ac50913cc283460 0xdd0bd8d7ddd79cddddda730ddd85d04d44d6d64d4 0x5a0346c9182b3c94072124137056c18ab42a5187983506b72b79c549a61c238430 0xdbdd8d33dad79d0d99d8addbdda0dddd0ddbd6dad 0x43b80ac9672bac598726241c7659c805342051ab6438b9a76b73514921aca30048 0x363dd767c0ad9ddb5dd07dd51d0d7d07d0dcd63dd 0x1a7496c0382b0c586423201386598c35b42a518764ba06372b19507910ac29346c 0x4bd3dd0b79dcdd6d5dd6ddd5dcaddd3ddddd8d9dd 0x9a7386cb042b0c54872624137089456ab32b0857a036a9b7297ac849b1ac253460 0xddd5dd3d616cd85c1d18ad6d1c1d11dddddcddadd 0x9a73b6c1482b0c5a1627201369c9685b3a2b7514640c89372701c5493b8a283560 0x43dddd84adadddc1d810ddd5dadddd70d6dddd36 0x147806c53a2b0ca487562013769468b913295ab76738c4b91ba0c54029a2103468 0xd753da3dcddcdddc5add9d9dd29dc1ddaddcddd2d 0x1a78b90c532b3c5486072463c919c815b620713b6130a9876b7ac54925a28a3460 0xad05c6ddc6d0d4d07d4dddddd2ddd407d4ddc9a27 0x1a4896c5732b0ca4862724106959c351ba2ab0315b3804672719c549071ab3c468 0xd7d73d7d7d0cdd6ddd356d8b0ddd6dd6dd60bd9d6 0x1b436ac058240cab8967201396c9c87b3624b51a6058b9376172c5420a1a37c40b 0x753dd4d87dadd4a7daddddd3d2d85dddd9dddd2d3 0x6a132749581432a89b7297b0ac0683b71a5b62480958b144319671a2560872453 0xd9dddadd7dbd4cccb6cc9cc7cc5c675ddbddddadd 0x1ba803c7542c0359862b291a6034c8b3192b51076438a6b70271c54927aca5b460 0x95ddd9d87dd67d6d75dd6ddcddddd9ad96dcddd8a 0x5a7649c0182b0c64872324130659c81ab62b5107a035a987627ac1492bacb93360 0xdbdddd383d3dd4d7dd41adbdddd81d3dd4dd89add 0x1a745c9b362b0c9486232013c499c8ba542ba5876730b8a462109570251c18346c 0x358d63d3daddd8ddddd6dd4ddda513dd80dbdddd 0x1978a4c036270c49862b2ac30b89185cb32b345767b509386a10c57429a9183a64 0xd7d5563ddd4dba45d4d56dbd0dd3ddd04addddddd 0x347906b5a82b0ca9862460137954c85193216b37a438b957207ac540c1ac273460 0xda2dddd871dddcdb1ad51d195d18d2dddd6bdddd6 0x897604b5ac2b0ca946212a13c784c859132b81079538b9676072c12901acab3365 0xd1dd533d704d5ddbdad56ddd1ddddd3ddddbddddd 0x1a70b52368c70c34862b24836b19cab5342b51873610a9540972c14937aca824b6 0x46d6d800cdddd7dd7da85dddddd56dd6d98dd9dda 0x4a7056c1b82b0c69872329136844b819362156873430a9c7027ca54927acab3160 0x935bdddddd3cd5dc9dd15ddddd15ddddd9dd1ddda 0x3a5406c978210ca98624b2937859c8123731508a64651b870ba2c54932ac173460 0x4ddbbd7dcddcad61dadd6d1bdd75d2d7dbdc9b9dd 0x1a704569382b0c6472952913c074c185b327518b6b38a9579602a8420baca7346c 0xab938d3bd45cdcd696d8d0ddddcddd35d4dddd4da 0x1a7856c034290c645a2b26430b74c9b16a2b1953a738a9b12510c87968ac2634b5 0xd30ddd8835acb59bd0d5ddbd0dddddd0d9d44dddd 0x4a70b1c5382b0ca9867329637044c839162b5167a40851396a02c74291acb73b80 0x9d13d658361d57dd9a5dddddd2d81d351dd9512dd 0x123476c958a45ca9860390635b77c8b0a42ba1856135b9807240a549201ca7332b 0xddddddd3ddcbd6b0ddb64bd92cddd3add0c8dd2d 0x567309c4182b0ca49683241370c9c8ba36218b57a738b964620ac55241a9173460 0x61dddddd7d9ddddb4d40d0ddb21d6dd80daddddd1 0x3956c1a82b7a0c864b59b3407581689c32b2507a931a9572b7ac542038c1469460 0x6ddd7d26dc1ddddad0d4ddd68824d42d3d1d4d9dd 0x94730ac5182b3ca087242a716939c8165a2451076638b9542b7c354907ac2a3461 0xddddddddd0d6d0dd6d0d6ddbdddd1dd5dddb5dddd 0x1a7643c0582b0c54892324907619c8b1342b1587a1380b676279c54925aba73460 0xddadcdd639dcdddddda0ddbd0ddddddd5b9dd5dda 0x197346c5a8240ca9862b201367c9c8315621ba876058b9372b74c54917a0293460 0xddddddbddddd54dddaddd4dbddddcdddaddd5dddd 0x35ab41c978240ca58627201367a98cb1532a1835673069b52b04984905ac2a34bc 0xddd7d6dbddd6d4dddddd14dddcdddddd7d1dddd76 0x374ab65908cb0c4986252493c01968b13a2b68537035ac872a74c14971ac2b3460 0xadd0ddaddd6d7dd51ddd71ddd1ddddd68b6d2d576 0xca730819b42b061987239543c614c5a236ba710c2238a9676b701c49250c503468 0xddddddddd0dd6d51d15ddd8d9dadddd7dd4ddddd5 0xca730819b42b061987239543c614c5a236ba710c2238a9676b701c49250c503468 0xddddd6dddd8daddddddddd8ddd9dddd7dddd5dddd 0x1b734609a8270ca9845ba6134024c821362b58079035b9681274c569cbaca73460 0xdd3addd3dddd9dd79dd2ddd5d2ddd1d58ddcddddb 0x847352c0ab9b0ca975239013a684c85b3a2b8157a43809676a71c59b412c273410 0xddd666ddd1dc4d2ddd0ddddd1d9dd200db1cdd145 0x1a75b690384b0c698523291347c3c851ba206a71b73459082b14c5ca0716239406 0xdddd77d8dddd0dddddddd2ddddddddd4dddddddd5 0x2591ab748317843652a347608c06c2194523ab16b82039a1487599a57430b6172 0xd5ddb8dddddbd6dddddddddc7cddddddadddddd6d 0x5b7304c9a62c01a9873442137609cab1538b50476264b9370861c529a14cba3718 0xdddad62dd1dddd7dddddd8d3dabdddd5dd1cddddb 0xca38b765042b06841723921c76514a8c765ba93702c0a93738106549250b1a3468 0xdd28dddddddddddd5ddddddddddd9dddddddddddd 0x19784605a3cb0ca486252053c719c81b5a2a5137b13809672970c54967ac2a3468 0xdddd3dddd4dddddddddd0ddddddddddddddd2dddd 0x1a7496c0382b0c586423201386598c35b42a518764ba06372b19507910ac29346c 0xddadddddd9ddddddddddddd4dcdddddddddd0d9dd 0x147056ca382b0c6597232a730614c819562b8167313049b8a274c94b275cb839a0 0xddd0dddddddddddd9ddddd0ddd58ddd85dddadddd 0x1a7346c0582b0ca9852424930619c8513a012ab752187b657b0ca44963ac293460 0xddddddd3dddddddbdddddd6dddd8dddddbdddddd5 0x147806c53a2b0ca487562013769468b913295ab76738c4b91ba0c54029a2103468 0xd7d8dddddddd5ddbdadd9d9dd2ddcd35addd5dd6d 0x8a5c10b3764b63a75914756341819ca4300a68b74835cb271b4569709c8ac0695a 0xdddddddddd0dd9ddddddddd2dddddddddddd3dddd
theorem inkColumns (i : Fin 41) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<41)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<41)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 41 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 41 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863420437008,#[0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22, 24, 27, 25, 26, 28, 31, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 27, 29, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 41 at i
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
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1036) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 1036) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P1036
