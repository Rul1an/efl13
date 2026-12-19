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
namespace EFL13M33Three.TenCompact05P268
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 268, 769, 1538, 3073, 6146]
def xs : Array Nat := #[532, 548, 580, 644, 1044, 1060, 1092, 1156, 2068, 2084, 2116, 2180, 4116, 4132, 4164, 4228, 1296, 1312, 1344, 1408, 2320, 2336, 2368, 2432, 4368, 4384, 4416, 4480, 2576, 2592, 2624, 2688, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 2564, 4612, 5124, 2568, 4616, 5128, 5376]
tenPlans 0x54028112085045012408a04a40510284141094049024412105402901440a108c045022411104c025012409102c01500a405108424112049014442211104881424211108484141420910448214 0x300540090044021010408104042011004800b00540090044021010408104042010c04500240110084041020410106022801200880420208102060028012008804302040c0050024011008404102040c0050024011008404101800a004802201080600280120088028012007 0x1ab867c9503c07a98b23294b06854c358762510b68370951621ac0492bac1a5468 0xaadddd647ddbdd9a95d2ddda57ddd1dd72dd4d34d719ad1 0x147306c9a82b08a736242c106a854c895162b017a487b963123a9c452ba0b38460 0x3dad5ddddd9dd75ad3556dd55d6dd6cdddb9d3d95dddadb 0x647301b95c2b0c458723c92306854695138ba6015735a9182b048c49a71c2a3460 0xd872d8dd1ddddbdd9d1dad8cacd2addcdad9daddda66dad 0x5a7346b108cb0c348921241306951c83ab42b9076568a9b7721ac94521acb73460 0xa9dd8d6ddddd6dd00d92d9dddcddddd962ddaddddc59ddd 0x107356c9a82b0c496723927386154c8b5360b519a138ba69a074c540271cb23460 0xdaa2dddddcdddbdd8d5dbdddd5d22d6d4cbaddda4ddcd2d 0x1a7b05c9382b0c598623941327853c8b15662507aa38b9276b04c14917ac235460 0x4dd2d6d0dca47dd4d0a6dd9d98d4dd0d4cdd4ddddddc4b2 0x1a9856c0b32b0c49723a291386754c8615b2a351b708a6391b04c54925ac973460 0xd7d3d3addcaddddd86dd6d0ddd5ddd6d4cd6ddad4ddcdbd 0x1a73465908cb0c698723291306854ac1b562b60780c839b77a1458492a3c132460 0xdad5d834dddddd9a98d2b5d5dd51ddddd2dd4dd54d59cdd 0x3a794bc0582b0ca98624201379858c14ab92a51366380b972470c5b9610c27346a 0xda5dddd4dadd1dd51d64bd1dd51ddddd86ddddd5d65cd6d 0x847352c0ab9b0ca975239013a6854c85b3a2b816a43809676a71c59b412c273410 0xddd2ddd12c4d2ddd00dddd1d9d1200db1cdd14dddd2c1d2 0x6a78b1503c9b0c1489239043c6754c521a629351a70a59386b0ac24971ac273460 0x8d3add341ddbd2dd58d28d8ddd52dd6ddd2da7d4dd26ddd 0x1a75b690384b0c698523291347853c851ba206a7b73459082b14c5ca0716239406 0xddddddaa6d0c69d69dd2ddddd8ad04dbdd8d4dddd0d94dd 0x5a7812c03b4bac09872624c376859586b0426017a4b8a9375ab0c14931ac293468 0xddddad41dd617cdddddd6ddddd1d3019dcd6d3d90d5dd3d 0x2591ab748317843652a3476085906c2194523ab6b82039a1487599a57430b6172 0xccd9c8ac6bc6abddcddcdc7cdcc7dcacddccdcccdccdcdd 0x1a7346cb582b0ca985242913068c4cb39a6285a76560b983a210c7492b1c138465 0x955da864d0d7d79dd35dddbdddd1d5d90dba4dddddddbd1 0x743b0a195c2b0ca95623961c02854c8ba762087a573549686b1435492ac0183c60 0x6852d6ddaddd81dd85dbd89d98c1dd7dddcd4d1dd7dd821 0x1a7806c5b42b0ca9862727136485498bac36b50a94385cb71270ac7920a1b39468 0xddd093303cd96d5d5d6dddddd5cddd0d64dd9d6c06d9ddd 0x46b15a093c2b0c89765a2413c0859c85a732b850a43ba9676217c04921ac173b68 0x787ddb3dad9d8bd0dd6dd8d2d7dd3ddd7dddd2197ddddd1 0x197856a0b3cb0ca489262413c6859c86b342b3a767980b345290c141207c173468 0x4dd394ddda05dadadd52dd0dd3d1ddadd2d6dd9d0c5cdd1 0x1a386459bc2b0c4987262410c6759c7b1642b0516a3059b76283c14927aca83340 0x87d0dddd0d9d75dd58d8d0dddd5ddddddddd38a93dd8dba 0x1a7806c9532b0ca98724291376854c81a36213506468b935527ac0492bacb03468 0xaa53ddd0dcd7bd9d90ddbddad35ddddddcbdddddddd9ddb 0x3a5946c718290ca4862bb613708c4c76a31285170538096b2bca914901a532ca65 0xadd2d814dd0ddddd78dddd9ad51235dd60dddb6dddd9d6d 0x7a130689b4230ca4962b2910c4854c8b5362b6175738596b5a93c17401ac230a68 0xabddaddd6cdcdd9a895dd8dadd1db6d4dddaddbddcd9ddd 0x1ba854c967240ca98623921307856c8753b9b401323806b76a70c51b259c4234a8 0xd632ddbd3cbd4addd75ddd0dbddddd7d0c9d9dd6dddcd24 0x6a7142c908b90c54723b2316b7844c865b36a8029038a9b75b7c314901ac1a3465 0x30d1a3addcdddd9d8ddddddda8dddb0ddddddd1d60d9d61 0x3476b950a82b0c8479262710c6859cab1544308ba53209676b718c4921aca53460 0xdad5d8619cdcdd18ad1dd5dddddd3d7d18dd17a9dcacddd 0x796345c2a801cb3905262463bc859b814732a51c6780591c6b10c2794a33a9846b 0xdaaddddddbdb516a804ddd1dadddaddddd2dd46d0dad01a 0x1a78b0c536406ca9872b241376859c831b46b201525809376a57c1490bac293468 0xad7ddd4bdcdd0d5ad3ddd2dadd74b7d9dc2dddb9ddd440d 0x3a78b690c1470ca9524b241309859c84a136021a543809721b72c57b68a5c63960 0xdcd15dbbaddb6ddd85dbd2d6dc16dd4d2dddd6d5d6cd86d 0x1ab346c9572b0ca9852340137685968527124b1a5738c9b0ab10c5492610ca3368 0x8b7db3ddc9d8cd6d0dddddd4872d7dd0d7dddd5d2cdddc 0x1a3546c908240ca9762b2063b7859cb5874248136730b1982a10854960ac25346c 0xdd7daddddc7d6ddad585ddbdc8dddb1ddd9a9db1ddd1d6d 0x19a806c5372b079a862c243760859c85b7423b1a54185b6729b0c54930ac2a3468 0x4d3d944ddcda6dbdd56ddcdd377ddd1bd779d3ddddddd3d 0x1a6345c9b82b0ca93526241306859c8ba732081a675b09386214ac4917ac783460 0xdd77ddddd0945ddd8d5d0dddd8dddddddc764d79dd7c41d 0x3a704659182b06a9752c2913c6854c8b1562b8a35530b9670274c14921ac783460 0xdd0ddd4acdcdb9a9d1dbdddd6dddcd8ddbd4ddddd79dbd 0x3a7546c9082b0c1476252453678c9c851466b8a30730a2b8921ac54b01acb83564 0x107d1ddddd9ddd1d8dddbd51d8adddddddb1ad5dd0ddadb 0x79345bc0682b0ca9162326137a8596ab15c2105a843709bc5276c88924ac493310 0x4dd5d8d1dc0dad180dddbddddd5d36d8ddddd141dddddd4 0x1a9306cb248b0c8965732713860c4c8b1362b598a43a9567271ac54a071c280469 0x755747ddddddd9dd0d506532d6ddd595ddddad35ddd5add 0x9a53c680b12b0ca1243620437985968b3748b42a590b12755720c46c31a5ca1468 0xdd7711d467dcddda1dd364d81dddddddddddddddddcddbc 0x1a7046c9b82bac79802324130795960b15c2b53a683509bc4271c56127acba8460 0xdd55883a6cd4ddd6a84dd53dd5d1dd446ddddd4dddd6dd4 0x3478691bac2b0c5486272913c7853c8b1564b521a238b9076a70c50927ac459468 0xdaad5da6d4dd9dda4d16d5dddd6ddd7d0db9ddda0dd9db4 0x5476b0c9382b0c4986212013958c4c8b1532a58b3730a9686b14c54071aca73470 0x6ddddd31dddddd1d9d6dadddadd1adddddadd7add7a9dda 0x3a7846c05b2c01a48b262013b6844ca69b36952ab238097b0718c54921ac1a3460 0xd55dd751ddddd795d89d9ddd95dd35d9bd19d759d7558d1 0x5a46b079182b0c1986241463c0829c82a56a108b323509876b7ca5495bac173460 0xdaddaddd3c9447ddddaddddaddd44dddcdd44dd9d52ddda 0x1a7396c0b82b0c4937252413068c9c8415b2b8516058a3b7a274c5b9671ca93460 0xad5dddd9dddd64d683dddd5dd8dddd594ddd96adddd3d6a 0x59436170a8240ca9862ba21cb7059b825760b5a484385927623a7549c1ac193b60 0x3dd78d36cbdb1ddd00d6bddcdd6ddddddcdddd1ddddddc1 0x387659c0124a0cb4795624c706359a845b323b17a13809676a20b529158c47346c 0xd1dd8d6d9dbadcdd8dd5db02cd14db1dddbbd1d9d1bd81d 0x1a78b6c0342b0ca9852320136c854c8b1562b5916438095712a0c54920a7ba3468 0xad3d5d6ddddd77da9dddd59adddd3d99dddaddddddd9dd6 0x1ac4b630752b07a4862c214309869385ab4cb620a028196717a2c5497bac153468 0xd77d5ddddd9d6cd3d56dd3ddd8dc3dd9ddd9dcddd7ddd7a 0x91b846c0532b0ca587212a7304859c851762476b5b3809612910c7b941ac2a3468 0x1d7dd3676cd4addaddddd70d4d6da06ddcddd479dd5cd4d 0x5a7841b9632703694a812913c6054c851362a0cb6730a98b6b42c52981a54387c0 0x80ddadd4dbdcd79c0dadd0c2ddcddddddddd2da5d849ddd 0x3a7401c9b8240c29875b20c31695958b1346a5217438a9176b72c50279aca53460 0xdbd0566ddd65dcdd0d16d446addb0ddddcdbddacd76dd4a 0x1a346059b82b0c53a82790317485718b25a293a1648709ac6b72c509421c653460 0xdaddccd6a7d6dcddddddd5d59c82dddddcd9d46d2c6da46 0x1a78c6b034294ca783502013cb853581abc2b597603869b7241ac57960ac156408 0xdddb5d0d6dd59d04d4ddd592bdd1d4d4dbddd63d36b9d6d 0x1a7306c5b8270c64392b241306859a8b153258016758943c2b0ac14769ac2a3460 0x4bd59ddd9cdd6c7a4ddddddd58ddddd49cdbad9d9dd4d6d 0x9a7816c05b2b0c5876212463098c9c48a162b5136a3894b79270c5b6214c5734a8 0x455dabd13add4dd54daddddddaddd514ddd41adddd9ddd5 0x1a745c9b362b0c9486232013c4959c8ba542ba576730b8a462109570251c18346c 0xd35663daddd8ddddd6dd4ddda513dd809b9ddd8dddddb1 0x1a756bc9082b0c94835a241396859c845362a7016508a4b7627c911b23ac7a4460 0x403ddd6d3cddb4dd0dddb5d2d7ddd704bdddd27dc57dddb 0x1978a4c036270c49862b2ac30b859185cb32b34767b509386a10c57429a9183a64 0xdddd663d4dba45d4d56dbd0dd3ddd04addddd8dddd1d8dd 0x1ca30475682b0ca984232913a6854c859362b107a738b469621ac5b029cc1374a0 0x9dddcb6047ddd79d05ddbdddd8dddd6dddddddd5dddcdd1 0x1a780659bc270c9485ab291306854c8ba536b10757382a4ba210c574269c4b3908 0xabddc33d3ddd6d99ddddddd6dcddbddddc49d2d1dd4d9d1 0x147305b9a8280ba4752c2913c60549a81b62c107673854bc62108b4925acba3469 0xdaddd66ddc6d5d79d05dcddadd5d9ddddddaddd1ddb6ad1 0x1a7346c9082b0c698724241306859c15b638ab016035a9b77cb2852964a4a38730 0xdddd583ddc94d5bdd8dddbddad7d4ddddddd4d79ddddddb 0x1a7856c034290c645a2b26430b814c9b16a2b197a738a9b12510c87968ac2634b5 0xdd30dd85acb59bd0d5ddbd0dddddd0d9d44ddddddddcadd 0x1a7046c5382b0ca486539213706445823b6b951a3238096c0a7bc5491bac279410 0xddbd8ddddc57dcdad2db6ddd9d6dd5d9bc59dd2dddd5d1d 0x1a2846c037970ca9862b9213058c4c85ab63079a6768590ba214c549321c173468 0xbd3dd7d46b52d5ddd5ddbbb3ddd1bbbddddd43bd4dddd31 0x1a7046cb38290cb57624261307855c869b32b841a730a968420ac1192ba5c834c0 0xdd7d5d34dcb4dd9d8dad9dddd8dd3d49ddbbadd5d5cdadd 0x6a4309c5b8291ca4872b7b135064ac5b23662017573859246b01ac49217c396410 0xddd388d1daa09ddd58dd9d1d40db2ddd1c5bdd3dd5d95dd 0x567309c4182b0ca49683241370a59c8ba36218b7a738b964620ac55241a9173460 0x6a1d8ddd9cdddb4d40d0ddb21d6dd80daddddd19dddddb1 0x7496ca582b3ca1894b6213b685a984c67532074c973a9561b23854c01a21639470 0xd2254b20dd00d900ddbda5dd1dbb075da1d5d4ddd9d4dd7 0x14635c09a82b0ca8752420c31685417ba3c26817a43809b752ba914926acb73460 0xdad3d8ddddd57d9d8d05dd9d6c5d0d0dddb6ddd93161dcd 0x1ab54679082b0ca486532413c7959c85a742b01a6760b938a21c95432b1cb83460 0xd0dd8d3d3ddc6ddddd65d752d8dd307d67d9dd61dd5dddd 0x1ab54679082b0ca486532413c7959c85a742b01a6760b938a21c95432b1cb83460 0xdddddddddddcdddddddddd52dddd30dd6dd9d2dddd7dddd 0x1ab867c9503c07a98b23294b06854c358762510b68370951621ac0492bac1a5468 0xaadddd647ddbdd9a95d2dcda5dddd13d4cdd4d34d71cad1 0x147306c9a82b08a736242c106a854c895162b017a487b963123a9c452ba0b38460 0xddad5ddddd9dd75ad3d55d955d6dd6dddcb9d3c15ddcadb 0x647301b95c2b0c458723c92306854695138ba6015735a9182b048c49a71c2a3460 0xd8d2dddd1ddddbdd9dddad8ca872addcdbd9da7dda66dd2 0x647301b95c2b0c458723c92306854695138ba6015735a9182b048c49a71c2a3460 0xddd2ddddddddddddddddaddcdc72dddcddd9dadddddddd8 0x9a734c50b82b0ca486235913c7844c8b13682051ab3209676970154927aca8346c 0x6ad2ddd1addddd1ddd1ddddddd5dd07dd5d5dddd0d79d2d 0x7a134659c82b0c5486a32918c0654c9b3562a01b673a09b61b30c54729a2c58891 0x3d1aa8d4dd0ddbdd98ddd0d5d81d8d740dd942dddd7ddd7 0x107356c9a82b0c496723927386154c8b5360b519a138ba69a074c540271cb23460 0xdaddd7dddddddbddddadbdddd572dd6d4cbddd774dddd2d 0x1a7350c9b84b0c7986252093578c968b53a841b6a120a43c6a72c54937ac183410 0xddd0d7ddddd6dcddd0d5dd274ddd40dd2d9793d4dd14db1 0x1a7350c9b84b0c7986252093578c968b53a841b6a120a43c6a72c54937ac183410 0xddddddddddddddddd0d5dd27dddd45ddddd4ddd9dd1dddd 0x1a7350c9b84b0c7986252093578c968b53a841b6a120a43c6a72c54937ac183410 0xddd0ddddddddddddd0d5ddddddddd1dddd9dd3dddd7dddd 0x1a78b03954240c3a862b2019c7859c4ba1821453a504a9876b72c329a710138460 0x6d5dd7dbd3d6d3d3d5668ddddd66dd76ddc9dd6dd57d8dd 0x47b98a136529863457113b5786a05463287152c603a82412697ab9108c04c7ba3 0x442dddb9cdddcadcddb9dd2dd4ddddd2dddddbbd50d5ddb 0x5a73b9081c280c74b621261347b59c18a5627518a83509646ba2c52971ac493460 0x6d73d63a9ddbdddddb0bd0dd4bdd040bdc49dbd93ddddda 0x1a735cb9082b0c6475236913c7854c9513b02867a732b4896810ba4a291ca0346c 0xd0d2d8dadddddddad0d5db6ddd512dd4dd96dda102dd92a 0x1a3456c0982b0c497623201389459c8b1542153ba03a89b72b7ac54069ac258360 0xdad577dddc7d6b7d8d6d4d7dd566d87ddc7da7d1dd7ca61 0x1a7946b5382b0ca927432013c4854c85a165b812a2380967407ac16917acb93b50 0xa3dd76ddcdcdddd80dd6dd5dd7dd0d4dddddd7d5c49ddb 0x482b5a13961984253672538769a0763451a369c1908165217a0b42b89c05ab483 0x4ddddddbddddcaccdddbdddaddddd7dbddd4dddd0ddddd4 0x197806c5ab2b0ca98623201364859683b5a2ba176759bc341204c5092b7c873410 0xdad59dddddddd3ddd4d8dd5ddddd3ddd4ddd4d61d6dc4da 0x847352c0ab9b0ca975239013a6854c85b3a2b816a43809676a71c59b412c273410 0xddd2d7dddc4dddddddd5dddd971200dbdcdd14dddd2c1d2 0x6a78b1503c9b0c1489239043c6754c521a629351a70a59386b0ac24971ac273460 0xdd3add341ddbd2dd5ddb8ddddd52dd6bdd2d47dd8d2d8bd 0x1a75b690384b0c698523291347853c851ba206a7b73459082b14c5ca0716239406 0xdcddcdddad0d69d6ddd2ddddd8a106dbdd2d4dd1d0d94d1 0x347056c9a82b0ca1862429137c854c56a393851ba4b806972b7ac94931a5273460 0xda1dd8d1ddddddddd0ddd00ddd6dd7dddcdd1dddadcdddd 0x347056c9a82b0ca1862429137c854c56a393851ba4b806972b7ac94931a5273460 0xddddd1ddddddddddd80dd01dddddd7ddddddddddadcdddd 0x2591ab748317843652a3476085906c2194523ab6b82039a1487599a57430b6172 0xccd9ddaddbcdabddddd1dc7cddd7dca1dccdd6cc6dd6dd1 0x8a735421963829cb145296154700791b641a68c5b2058a4368247a07989375b21 0xddadba5dddccddd7cdd3ddddaddddd4dddddd7d60ddddd3 0x5a314670b8241ca9862b20136785ac85b7625b936b3509860214c74921cc1a3450 0xdadddddddadcdd0d9dd4d797dddddb99d78addd9dd7c4dd 0x46b15a093c2b0c89765a2413c0859c85a732b850a43ba9676217c04921ac173b68 0x6d7d6dddddddddddddddd8dddddddddd7dddd219ddddddd 0x3a74b6c9082b0ca97625201395849c561b338521620896571b7ca4432b8ca73460 0xaaddddd16c5d5d140d1dd5da87dd0d0bdd9d97d4c9ddddd 0x796802c51b4b0ca98623241307859c87a342153a643859b76b70ac4921ac190468 0xdd30dd4ddddddd5dddd0dddd1dddd0dddbdddd6d5d7dddd 0x796802c51b4b0ca98623241307859c87a342153a643859b76b70ac4921ac190468 0xdddddddddddddd5dddd0dddddddddd7ddddddd1dddddddd 0x3a5946c718290ca4862bb613708c4c76a31285170538096b2bca914901a532ca65 0xdddddd1ddd0ddddd7ddddb9ad5123dd460dd4d6dddddd6d 0xca38b765042b06841723921c768514a8c765ba9c02c0a93738106549250b1a3468 0xd0324dd1dddbdd5daddd7d954d9dd7297d19dd7d07d6a2d 0x1a7349c5086b0ca48925201356845c8a1b3914a782385b676bac70790b1c234439 0xddbdaddddddd9dd0dd0dd2ddddd0dd0ddd2d5ddddd6ddd1 0x5a70b4c631280ca973242413057c9c681b32a3b867580936b210c5492a1ca904ab 0xdddddddddddd4d7addddddddddb1dd59dd6dd7dddd5d6dd 0x1ab346c9572b0ca9852340137685968527124b1a5738c9b0ab10c5492610ca3368 0xd8dddd3ddc9d8ddad0dd6dddd872dd640d7dddddd2c6ddc 0x1a3546c908240ca9762b2063b7859cb5874248136730b1982a10854960ac25346c 0xdddddddddbddbddadd65dddacddddbddddda97dddd7dddd 0x19a806c5372b079a862c243760859c85b7423b1a54185b6729b0c54930ac2a3468 0xdddddd4ddddadddddd6ddbdddd6ddd0ddd7dd3ddd6dd1dd 0x1078b6c9a42b0ca98723297314854c8b1562150ba43809612b7ac56907ac253468 0xdd35dddd0ddddd9adddd6dddd5d73dddd4dddd7dd1ddadd 0x34b761a298157cb3482294a67b5019b8a624a5c80893a56235817097451b62743 0xdddaddddddc7dddd9ddd6dddddddd6ddd1dddd4d8dddddd 0x3a780619b5cb1c6082542913c6874c8b59a2b503a438a9577a12c54206ac173408 0xdd7dddadddddddddddd2ddddddd195dd2dd9dddddd6dddd 0x1a9306cb248b0c8965732713860c4c8b1362b598a43a9567271ac54a071c280469 0x7ddddddddddddddd0d5d6532ddd1d5d5ddbdadd1ddddad1 0x9a53c680b12b0ca1243620437985968b3748b42a590b12755720c46c31a5ca1468 0xddddddd4ddddddddddddddd8ddddd7dddddddddddd9dddd 0x5476b0c9382b0c4986212013958c4c8b1532a58b3730a9686b14c54071aca73470 0xddddddd1ddddddddddddddddadddd9ddddadddddddddddd 0x3a7846c05b2c01a48b262013b6844ca69b36952ab238097b0718c54921ac1a3460 0xdd7ddddddddddd95d89ddcdddddd37d9dc19ddddd7558dd 0x387659c0124a0cb4795624c706359a845b323b17a13809676a20b529158c47346c 0x881dddddddddddddddddddd2ddddd01ddabdd1ddd1bd8dd 0x1a7806c93b2b0c7986252410678c948b1a3235b1ab38596c1274c54907aca30048 0xdddddddadddddc54ddd0ddd7dd6d0ddd4dddddddd67dddd 0x5ca074389b273cba29480a825164517c28998b674543a26c903cb6a1078b5c420a 0xdddddddddddddddbddd0dddddddddddd1dddd6dddd1dddd 0x5a4607283b9b87369a42948037155b2a16318b39056927a44ba13c580710462b78 0xddddddddd2c0dd1ddd1cd2dcdddddddd1dcdd0ddddcdd0d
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
def ops : List Action := [⟨3582863420437008,#[0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22, 24, 27, 25, 26, 28, 31, 29, 30, 32, 35, 33, 34, 36, 39, 37, 38, 40, 41, 42, 43, 44, 45, 46]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 27, 29, 28, 30, 31, 33, 32, 34, 35, 37, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 47 at i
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 268) (decoded [7, 769, 1538, 3073, 6146])) (decoded [532, 548, 580, 644, 1044, 1060, 1092, 1156, 1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [532, 548, 580, 644, 1044, 1060, 1092, 1156, 1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 268) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P268
