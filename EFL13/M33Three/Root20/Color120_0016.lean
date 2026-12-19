module
public import EFL13.M33Three.Root20.Color120Table
public import EFL13.M33Three.Root20.Color120_0001
public import EFL13.M33Three.Root20.Color120_0002
public import EFL13.M33Three.Root20.Color120_0003
public import EFL13.M33Three.Root20.Color120_0004
public import EFL13.M33Three.Root20.Color120_0006
public import EFL13.M33Three.Root20.Color120_0007
public import EFL13.M33Three.Root20.Color120_0008
public import EFL13.M33Three.Root20.Color120_0009
public import EFL13.M33Three.Root20.Color120_0010
public import EFL13.M33Three.Root20.Color120_0011
public import EFL13.M33Three.Root20.Color120_0012
public import EFL13.M33Three.Root20.Color120_0013
public import EFL13.M33Three.Root20.Color120_0014
public import EFL13.M33Three.Root20.Color120_0015
@[expose] public section

namespace EFLM33Root20
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packed120node420 : Nat := 0x3881780b805601d80b405201b1007903b012c07402e00f80340102010007a039816805e025011803c4022c0f0061019809c03a01a0020804201bc0da06601b00c40480191008703f81f40ce05001a80b03811c06002600600280021810406502300e406802b00f0014400600260110018008282140d4069014008402800b00308046817c0a403800b80480200091008903d818006e02a00e003800e200c605101e00c802c0000da02d00f006202500c004c00e1c10006302800d805601b0c07b03d017c0a403400b8048014200ec03701980a80220030c08d039811805e01c0058018382080e206a01c80b40460080e05d01c00c803c0160a08903c80ec05c0210068014380080020000608b03c019c08e01a00c80300082010e07f03e818006a0300130090402100da06602b00e805001f0070804281a40a202c00e805001e00911a02ec100073033018c0b4036017801c402080f203401500740300110e06f02e80e803c01000680183821c0c005c02880980380160048804601780a402d014805c00a1c10807b03c012c060025010804c4011c05c0280060028002180d206701d80c805801f0070700c805001e00300105035019408c02b0058010301fc0ec05001a80cc010180da06101c00c404e02300d07038817c0720240090000368119044017c0b402f01280900081c10a07d03c817806e02e01180444018c0a203a01a0058000180ca06101c00c404e0030c06a02e81400780290058018381ec0f005c018004801e0070e04701300300120010a07303380c80580210068028382340e206d01680780380180040800d006402800e0010503781a4096035014004c0201c10407f0300158072033015007c402300f406602300ac03a01b00288d022208c02b00a803601600786045822010805e02380d805000c0048904682080e205201c00b404e01710085033018c07403401580780082010e07d03c819c0a003500d0704001dc0be05a01c809400e1c0040010000303501a409603b00e00400160051006101700840280030a06001e00c404c01f0068018381fc0da02400c804c01c0080e07b02e81700600290118048014200a204601b80c805801d00887d01de07803b8180078033015003800e20116084033017806c02d014007c402080f405101c00bc04601300408039819c07602100a0503880e40560240090000301b80b405601d006c01a0060e04701300300140010a08703f81f40d203501900b003c2003401600880140041411808502300dc05201d00c8024402340f606302f812c04a01c0080804401840ba052018009c02e00310089032814006801800580103e80dd
theorem color120node420 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bb5afcae6ebf44708c01ffffffaffdfffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 6 packed120node420).1 _ inv (by decide +kernel)

private def packed120node421 : Nat := 0x11606f03680d806202b0100014401dc0ce04201780b00420120050804302140f206e03180e805c01600389044021c0e805602580ec06401f0040904601e80c002300d804c01a1c0f6061028811807203000e80504011c07002600600240021811a06a01e009c04400b0030700b80540200030010503e81780a404e01a80d003c1c100071032815c05a01c00c003c401e00be05401b80940340190020803f80cc05402400700003680fe05402900e405402300d8700100040000c0de038018809002e0120040704681a80c204601e00500161c0e206d01680b003c01900507040018c0a202f00e005801e0051006e02b80e805c02b01000303822c0f2067025810802000d0030804481d0064026010800c301ec0f006002380c003a0130020803d017809c03501a00883017c0ac036012807c0121810c033013806802a00e00387d022607a037815005e02a00c802c381e4068027011003800c1810e06102b80ec05c02000a0010401780a4037019005c006180e204b01c00ac03e01a0090703f81f40e806701a80980460151008c037015806201b00b0020382240da06a01680700300070e0020008000181ec0a204702300e406001d0028804201e006602c0108030302340c605f01e009403c0100048803b819408402400780340141f408481d80c203c015003400e1811608003881940840360138048402100da06002b815805a0240098018481d008e03b018007c0081811204601b80c403c01c0028704601e80be054012808003600f1002f01300740140010a08502f008c0280030a01a00c005401c0020a06701d00b004201900600243821c0fe07d03d813806a03401100204823410c06f02580e005601000588031814407203200b00003680ed04301d80a401b00b805401c0081007301b009404201c0030604682300c604e01e00c403c0161008903d811806002a00c002c382100da05401d00b404e0230e08003280e40560200018603500e005c01f00085044012c08403b016004001a0091001900980300080020a08b03c81780a204700e806800a2010e07f01a80d00440000c07d03c019c0c0037019809800e200dc05f02b815804801200780284680e7
theorem color120node421 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf1afdae4abc0d648c41ffffcfffffdffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 5 packed120node421).1 _ inv (by decide +kernel)

private def packed120node422 : Nat := 0x11005601d80c805202400687030015009802d015008003600a1008903b819409c02200c00440062010e07f03e81ec0d205701a80700262408e04601800740100010c0780308174078033013802c00e2010c074033814404c01600a8040402080f407301c80bc04a01e0030800d006402800e0010504582100cc05a02580d805001f0048903180e806802b0108000301b807002c011803000a1811807102f814808403700b8048008274088038817c08403b00d804800e200e806501b00ac0420150018704200e806801d00c80400101c11206701b80b404c0200028702d015809603200f805c01a00a10087039818c09801a00b0050022200fe04e01800b003c00e0030704681840ba052028811804e009100020008000181e80a802f012808c0260040e07d037019806a0280110603c018008e03901980a80181c0ee029012006001617408d822c0ee05f01e00940300070e07b032818c06c034015808400a2010a05702600cc04000b0040704401d00a402900b80540061c0c005602580e004c0160c082028811c08c02a00e8044012200ce05401c80c805802300607043817406a03001380900261c0040010000303d016808403b017807801a0041007f03c013804401b00c8038382340dc06900f80700240060e07103300b405001a00800283e810b
theorem color120node422 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf4ad9a42eba4d658c41ffdbfffffff7fff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 3 packed120node422).1 _ inv (by decide +kernel)

private def packed120node423 : Nat := 0x1e40cc05401b80d003201200208040018c0be05a02b009403e00f0048904582100ca04c01b00b40560201008703981700ae0290120058381a805402300d804401600a0e08903380980420180068014380080020000608603b01740a4038013805c006200fe07d03d81e00c0035018004c00e24104039019808803400c00407034814408e04601d00c403a01c1008c036813807802800f003800c2009604201d80b805801500807d01b409c03b014007803600e0e08703180d00420160000602d012c07401a0080034302340d406502e811804e00b0028803b011c06602a00f80443019c06e031013007402a0060e05202100e40580170090024382240c004c01000600260030e00c0010004181fc0fa07901a80b80440190040804201980ac03601680ac0480041008003c017c060025007801c381cc0b805402880a404600a0fa046c110073014003800e1410406502600d00560110058014402180da06a01680900300150040803c017006e030013000c302340c604b01c00580260100048804601800a2031015008c0361c0ae05401c80b804e0200090702f80f004a0210000500600080020c0f206602380e803a01a00c8010401fc0fa06903380d40580220e07b02e813808c02900f007000c200b405602100cc03e00f0068028468111
theorem color120node423 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bd5ab4826e9b4d658c41ffb7fffffefffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 3 packed120node423).1 _ inv (by decide +kernel)

private def packed120node424 : Nat := 0x7d03d814805202300600143821c06a02f016004c0220070e06f030017c070031015009000c2010406a032818408c039013802c402240ce05c01d809804400d0048803f81b40cc05400d006402800e1008c042818c098037017008002c2010c07602e812c074033008000c4000800200006088038810804201b00b804801020116080028811c06c03201400744015805a02b00f805401e00a0e07702d013807802500f006000823405601900a003e0170070603b819406a018008801c302100ba05401380800061811806a02300a40360190058014401bc0cc04b01e00ac0240100e08203f818407203300f0050381c40da05201b80b40460080e08902d01080760240078034012200040010000303b011c07002e01500740081c0fa07b02e009804400c00307031817c09802f012808403400a10087033814406202c00b00543e8109
theorem color120node424 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x1bf5a8c2a4ebb45658c41feeffffefffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 2 packed120node424).1 _ inv (by decide +kernel)

private def packed120node425 : Nat := 0x1bc0a803a01880980460030e08703a01700ac03b014807c02a2010c08203c811c07002e01580744022010003601800a804800c0e08d03681a80ca061016809c0380071208c01b80c80400160078020380080020000605d02901080780170080034012200ee06902300e40660280058014401fc0f0060027006c03201300708038819c09802100d006002400a10085031816806802500f00500082006a02f01600880220060da01c80d004a0220000504401bc0da03b01880a80401c1040770300138070018009800c401a40a404601d00b003c01000488040015808403300f803c01a00810079031813004201a00b0028381e00c203601800740280040e08d03280b805601c00700143806c02e0120088008281c40d403c01680a40320070e07d03381700a8032013008c382180e805d013809002a00b0030802d00bc05000109a03ec0fe07803380c005802200707043818409803b01380840341c0fa03201180440180080c07401c809803e01500186046818008e03c01880a803a0061006d034813805a02800c004c014200b405201d007802000d0048704401c40ba042014809002e0121007a02e015006a0190078014382140c6037017008002c0040e08001b00cc04a01c00a001c3821810406a032811807002b0058800100040000f407a81dc0ca04e01c008803000e0e07101d80b40580210000604001840ae03601380580121c10c07402e807802a0100018704401e80de05202100bc02e0121008c036818006202a00d806400e200d4046014002c0140010c08501b80d005600d0020600980440180060010504381f406a030014806800a1c10407f03c80e405c02300a0020401e00ce05c02380e806602600e880318168078032012807c01e1f4057818009c039019804c0061811006902b80ec0380140070704682080d406503081180700270058904301e80ee04201780a402a0071008001b00a80480180068024381d00c604b01800ac03400a0e03701700740100010a08503c8168074034012808c008200360170090044004140fa07802e015003200f0060014402300e206d02900f005a02800f0803f819c06a032013008000c1c10e031016008802c0000da025c10c06d01d00b002e00e00387042811806e03101580740381c10e06002b009803e0160088024401bc0a403801780a80460030e05a02580d00260100068028381c40ba05c02a00b40520190e08b03b81080660210090020381fc0f006101a80c003c0140e0020008000181d00ca02400c00540160040e06a02b813007602e013808000a200fa06902380c805000f0060018402080f406302700e404a02200d88d022e07102e015c0ac03b01480900242010e07d030013006a0130088704101e809c038011006c02c0081008d01880ac03e00b0028604281b40ce054013008002800e10080032818406c02d013807000e200b403701400780120010c08603b0174096015008000c3811c06401900780300141808401a00c00340080020c08c04581d00c603c0180094042200de06902300e805e02c00e8018401fc072034015008c0001b407681fc0e805601c80c80360170040803b018406602100a000c302340ba05201680780380100028804601a80cc04601b802c0081c110080038810806c02701200484022c09603c01800a803e0160e08703e81800ae04c01a80980400091208203d01dc05e025009804400e20004001000030378138076031016008801a1c10a06d03380e804601a00707043017008e03801a003c0180061007901700a403a01800a80283e80cd03f81f409c03501a00a003c0061006701c808c03401400680243822010e06f02b80ec0380100040804301e80ee04601c00bc03a0041008b02e80d80640270100058381e40ec05f026012c05c02100508042814806e030014805c0061c104033013009002200c0028700100040000c11807803301500360190098038401b40d406901d00b40580180038804001d00b8056023807c02a00f1008d03280f006202b011002c3e80bf03f81e00c206001800a804800e1007602600d405801700a00443820810005601c80cc0360120040803a017407603201480780061c11005f02b80d804a0200080024401e80ee06f02d013805e0130068028482140d205101b80b80501810c05c02100d0030015007801c400080020000607d03c819c04201a00c803000a2011808b03681980780310158088402340e204b01c00b404c01f00308035019407402700e002c0081f405182180e8067013005802a010003880448170064020007800c302000e205401b008c0360120040803681a80cc05601d00b403e0191006302700e405e02b0110603781a40a2031014007402600a1008b03c8168096042010806801a0061208d02e811806602900e002c00a200fe076030815c06a02e0138090400080020000605201c00b003c0140070024382080f405f02600d004a0170088803c018008e03c01800a801800411a044c11a06902300c40380140058018401fc0ee06500d006002a00e0038804101d80c203301500440061c0ba05c02b80c805202400b00284021c0de06701a80980440100e07d03c011c058019007803000a200a804c01e00b804e0200090704481e40b404201d80d004200d1007401c80c003a01b00b8020382300e206d03500dc05a0280118804201980c605602580ac03e009100020008000181e80be05201c00bc04a01e00208d01e00e8067018006801c0070e06d03501980ca02d0158088014200e205c02b010807602900d8048402340ba02700f00700121810407902f80e006802500f8018401bc0d204b01a80b002e0100e05a01b80b80500010a08403d01dc05e02100680203806002a00f0018008281f406402601200640180040e08c044813002200b0028603f81d80c205701c80cc0400141005101e00c40540000ba028c109
theorem color120node425 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5a7d2a6ebb4d658c41fffffffffffffff) : Colourable 13 13 F := by

  exact accepted_sound lin tab120 (decode 12 packed120node425).1 _ inv (by decide +kernel)

theorem color120node426 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afd2a6ebb4d658c41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 123 (by decide) inv
  · have h : 0x3bf5afd2a6ebb4d658c41fffffffffffffff &&& row width120 keeps120 123 =
        0x1bf5a8c2a4ebb45658c41feeffffefffffff := by decide +kernel
    rw [h]
    exact color120node424 F lin
  · have h : drop 0x3bf5afd2a6ebb4d658c41fffffffffffffff 123 = 0x3bf5a7d2a6ebb4d658c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node425 F lin

theorem color120node427 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdaa6ebb4d658c41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 115 (by decide) inv
  · have h : 0x3bf5afdaa6ebb4d658c41fffffffffffffff &&& row width120 keeps120 115 =
        0x3bd5ab4826e9b4d658c41ffb7fffffefffff := by decide +kernel
    rw [h]
    exact color120node423 F lin
  · have h : drop 0x3bf5afdaa6ebb4d658c41fffffffffffffff 115 = 0x3bf5afd2a6ebb4d658c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node426 F lin

theorem color120node428 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae6ebb4d658c41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 110 (by decide) inv
  · have h : 0x3bf5afdae6ebb4d658c41fffffffffffffff &&& row width120 keeps120 110 =
        0x3bf4ad9a42eba4d658c41ffdbfffffff7fff := by decide +kernel
    rw [h]
    exact color120node422 F lin
  · have h : drop 0x3bf5afdae6ebb4d658c41fffffffffffffff 110 = 0x3bf5afdaa6ebb4d658c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node427 F lin

theorem color120node429 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae6ebf4d658c41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 94 (by decide) inv
  · have h : 0x3bf5afdae6ebf4d658c41fffffffffffffff &&& row width120 keeps120 94 =
        0x3bf1afdae4abc0d648c41ffffcfffffdffff := by decide +kernel
    rw [h]
    exact color120node421 F lin
  · have h : drop 0x3bf5afdae6ebf4d658c41fffffffffffffff 94 = 0x3bf5afdae6ebb4d658c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node428 F lin

theorem color120node430 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae6ebf4d758c41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 80 (by decide) inv
  · have h : 0x3bf5afdae6ebf4d758c41fffffffffffffff &&& row width120 keeps120 80 =
        0x3bb5afcae6ebf44708c01ffffffaffdfffff := by decide +kernel
    rw [h]
    exact color120node420 F lin
  · have h : drop 0x3bf5afdae6ebf4d758c41fffffffffffffff 80 = 0x3bf5afdae6ebf4d658c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node429 F lin

theorem color120node431 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae6ebf4d75ac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 73 (by decide) inv
  · have h : 0x3bf5afdae6ebf4d75ac41fffffffffffffff &&& row width120 keeps120 73 =
        0x3bf52fdac6ebf4d542041ffffffddfffbfff := by decide +kernel
    rw [h]
    exact color120node419 F lin
  · have h : drop 0x3bf5afdae6ebf4d75ac41fffffffffffffff 73 = 0x3bf5afdae6ebf4d758c41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node430 F lin

theorem color120node432 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae7ebf4d75ac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 104 (by decide) inv
  · have h : 0x3bf5afdae7ebf4d75ac41fffffffffffffff &&& row width120 keeps120 104 =
        0x2bf5abdae549d4975ac41fffef7ff7ffffff := by decide +kernel
    rw [h]
    exact color120node418 F lin
  · have h : drop 0x3bf5afdae7ebf4d75ac41fffffffffffffff 104 = 0x3bf5afdae6ebf4d75ac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node431 F lin

theorem color120node433 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae7ebf4f75ac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 85 (by decide) inv
  · have h : 0x3bf5afdae7ebf4f75ac41fffffffffffffff &&& row width120 keeps120 85 =
        0x33f5addae76bf4331a841fffffefbbffffff := by decide +kernel
    rw [h]
    exact color120node417 F lin
  · have h : drop 0x3bf5afdae7ebf4f75ac41fffffffffffffff 85 = 0x3bf5afdae7ebf4d75ac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node432 F lin

theorem color120node434 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3bf5afdae7ebf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 79 (by decide) inv
  · have h : 0x3bf5afdae7ebf4f7dac41fffffffffffffff &&& row width120 keeps120 79 =
        0x3bd5afd2e7e9f4b692441ffffffb7fefffff := by decide +kernel
    rw [h]
    exact color120node416 F lin
  · have h : drop 0x3bf5afdae7ebf4f7dac41fffffffffffffff 79 = 0x3bf5afdae7ebf4f75ac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node433 F lin

theorem color120node435 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ff5afdae7ebf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 138 (by decide) inv
  · have h : 0x3ff5afdae7ebf4f7dac41fffffffffffffff &&& row width120 keeps120 138 =
        0x1c31aedae7abf4e7dac416fffffffdffffff := by decide +kernel
    rw [h]
    exact color120node415 F lin
  · have h : drop 0x3ff5afdae7ebf4f7dac41fffffffffffffff 138 = 0x3bf5afdae7ebf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node434 F lin

theorem color120node436 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffdafdae7ebf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 131 (by decide) inv
  · have h : 0x3ffdafdae7ebf4f7dac41fffffffffffffff &&& row width120 keeps120 131 =
        0x3f0d0fd8e7eb74f7dac01bdffffffffbffff := by decide +kernel
    rw [h]
    exact color120node414 F lin
  · have h : drop 0x3ffdafdae7ebf4f7dac41fffffffffffffff 131 = 0x3ff5afdae7ebf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node435 F lin

theorem color120node437 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffdaffae7ebf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 117 (by decide) inv
  · have h : 0x3ffdaffae7ebf4f7dac41fffffffffffffff &&& row width120 keeps120 117 =
        0x3f7dae38c3e3f4f5dac41ff7dfffffbfffff := by decide +kernel
    rw [h]
    exact color120node413 F lin
  · have h : drop 0x3ffdaffae7ebf4f7dac41fffffffffffffff 117 = 0x3ffdafdae7ebf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node436 F lin

theorem color120node438 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffdaffbe7ebf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 112 (by decide) inv
  · have h : 0x3ffdaffbe7ebf4f7dac41fffffffffffffff &&& row width120 keeps120 112 =
        0x3ff9a6eb07ebb4f7cac41ffcfffffffdffff := by decide +kernel
    rw [h]
    exact color120node412 F lin
  · have h : drop 0x3ffdaffbe7ebf4f7dac41fffffffffffffff 112 = 0x3ffdaffae7ebf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node437 F lin

theorem color120node439 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffdaffbe7fbf4f7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 100 (by decide) inv
  · have h : 0x3ffdaffbe7fbf4f7dac41fffffffffffffff &&& row width120 keeps120 100 =
        0x3efdafbbe712e4f3dac41ffff7bfff7fffff := by decide +kernel
    rw [h]
    exact color120node411 F lin
  · have h : drop 0x3ffdaffbe7fbf4f7dac41fffffffffffffff 100 = 0x3ffdaffbe7ebf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node438 F lin

theorem color120node440 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffdaffbe7fbfcf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 91 (by decide) inv
  · have h : 0x3ffdaffbe7fbfcf7dac41fffffffffffffff &&& row width120 keeps120 91 =
        0x3ffd2ffbc7f308f7d8c41ffffddfffffbfff := by decide +kernel
    rw [h]
    exact color120node410 F lin
  · have h : drop 0x3ffdaffbe7fbfcf7dac41fffffffffffffff 91 = 0x3ffdaffbe7fbf4f7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node439 F lin

theorem color120node441 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffaffbe7fbfcf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 129 (by decide) inv
  · have h : 0x3fffaffbe7fbfcf7dac41fffffffffffffff &&& row width120 keeps120 129 =
        0x2dda0ffb67fbdcf7d2c41d7ffffffffeffff := by decide +kernel
    rw [h]
    exact color120node407 F lin
  · have h : drop 0x3fffaffbe7fbfcf7dac41fffffffffffffff 129 = 0x3ffdaffbe7fbfcf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node440 F lin

theorem color120node442 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffeffbe7fbfcf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 126 (by decide) inv
  · have h : 0x3fffeffbe7fbfcf7dac41fffffffffffffff &&& row width120 keeps120 126 =
        0x1b334ffbe7fbf8f7dac01edfffffffffdfff := by decide +kernel
    rw [h]
    exact color120node404 F lin
  · have h : drop 0x3fffeffbe7fbfcf7dac41fffffffffffffff 126 = 0x3fffaffbe7fbfcf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node441 F lin

theorem color120node443 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffe7fbfcf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 114 (by decide) inv
  · have h : 0x3fffefffe7fbfcf7dac41fffffffffffffff &&& row width120 keeps120 114 =
        0x3fefeda5a3fafcf79ac41ffbbffffff7ffff := by decide +kernel
    rw [h]
    exact color120node399 F lin
  · have h : drop 0x3fffefffe7fbfcf7dac41fffffffffffffff 114 = 0x3fffeffbe7fbfcf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node442 F lin

theorem color120node444 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffbfcf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 107 (by decide) inv
  · have h : 0x3fffefffeffbfcf7dac41fffffffffffffff &&& row width120 keeps120 107 =
        0x3fffcb554bfbfcf7da441fff5fffffffefff := by decide +kernel
    rw [h]
    exact color120node392 F lin
  · have h : drop 0x3fffefffeffbfcf7dac41fffffffffffffff 107 = 0x3fffefffe7fbfcf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node443 F lin

theorem color120node445 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffbfdf7dac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 88 (by decide) inv
  · have h : 0x3fffefffeffbfdf7dac41fffffffffffffff &&& row width120 keeps120 88 =
        0x3fffefffeb6261f7da841fffff9ffffff7ff := by decide +kernel
    rw [h]
    exact color120node383 F lin
  · have h : drop 0x3fffefffeffbfdf7dac41fffffffffffffff 88 = 0x3fffefffeffbfcf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node444 F lin

theorem color120node446 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffbfdffdac41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 83 (by decide) inv
  · have h : 0x3fffefffeffbfdffdac41fffffffffffffff &&& row width120 keeps120 83 =
        0x3dffef7fefdbfda952441ffffff77effffff := by decide +kernel
    rw [h]
    exact color120node372 F lin
  · have h : drop 0x3fffefffeffbfdffdac41fffffffffffffff 83 = 0x3fffefffeffbfdf7dac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node445 F lin

theorem color120node447 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffbfdffdec41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 74 (by decide) inv
  · have h : 0x3fffefffeffbfdffdec41fffffffffffffff &&& row width120 keeps120 74 =
        0x3ffeefffaffbeddb84841ffffffdbfff7fff := by decide +kernel
    rw [h]
    exact color120node359 F lin
  · have h : drop 0x3fffefffeffbfdffdec41fffffffffffffff 74 = 0x3fffefffeffbfdffdac41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node446 F lin

theorem color120node448 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffffdffdec41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 98 (by decide) inv
  · have h : 0x3fffefffeffffdffdec41fffffffffffffff &&& row width120 keeps120 98 =
        0x3fbfefefedbc39fedec01ffffaffffdfffff := by decide +kernel
    rw [h]
    exact color120node342 F lin
  · have h : drop 0x3fffefffeffffdffdec41fffffffffffffff 98 = 0x3fffefffeffbfdffdec41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node447 F lin

theorem color120node449 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffffdfffec41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 77 (by decide) inv
  · have h : 0x3fffefffeffffdfffec41fffffffffffffff &&& row width120 keeps120 77 =
        0x3ff7effdefff7dfc3c001ffffffbdffbffff := by decide +kernel
    rw [h]
    exact color120node325 F lin
  · have h : drop 0x3fffefffeffffdfffec41fffffffffffffff 77 = 0x3fffefffeffffdffdec41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node448 F lin

theorem color120node450 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffffdfffed41fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 68 (by decide) inv
  · have h : 0x3fffefffeffffdfffed41fffffffffffffff &&& row width120 keeps120 68 =
        0x3d7fcf5fe7d7fdf5fe541ffffffffebfefff := by decide +kernel
    rw [h]
    exact color120node306 F lin
  · have h : drop 0x3fffefffeffffdfffed41fffffffffffffff 68 = 0x3fffefffeffffdfffec41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node449 F lin

theorem color120node451 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffefffeffffdfffed49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 63 (by decide) inv
  · have h : 0x3fffefffeffffdfffed49fffffffffffffff &&& row width120 keeps120 63 =
        0x3ffb2ffecfffb1ffecd09ffffffffffd9fff := by decide +kernel
    rw [h]
    exact color120node287 F lin
  · have h : drop 0x3fffefffeffffdfffed49fffffffffffffff 63 = 0x3fffefffeffffdfffed41fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node450 F lin

theorem color120node452 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffeffffdfffed49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 124 (by decide) inv
  · have h : 0x3fffffffeffffdfffed49fffffffffffffff &&& row width120 keeps120 124 =
        0x36661fffebfffcfffe949f9ffffffffff7ff := by decide +kernel
    rw [h]
    exact color120node266 F lin
  · have h : drop 0x3fffffffeffffdfffed49fffffffffffffff 124 = 0x3fffefffeffffdfffed49fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node451 F lin

theorem color120node453 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffffffffffffdfffed49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 108 (by decide) inv
  · have h : 0x3ffffffffffffdfffed49fffffffffffffff &&& row width120 keeps120 108 =
        0x3fffb6ccd3fff9fffed01ffedfffffffdfff := by decide +kernel
    rw [h]
    exact color120node245 F lin
  · have h : drop 0x3ffffffffffffdfffed49fffffffffffffff 108 = 0x3fffffffeffffdfffed49fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node452 F lin

theorem color120node454 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffffffffffffffffed49fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 89 (by decide) inv
  · have h : 0x3ffffffffffffffffed49fffffffffffffff &&& row width120 keeps120 89 =
        0x3fffdffff6d552fffe449fffff5fffffefff := by decide +kernel
    rw [h]
    exact color120node222 F lin
  · have h : drop 0x3ffffffffffffffffed49fffffffffffffff 89 = 0x3ffffffffffffdfffed49fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node453 F lin

theorem color120node455 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffffffffffffffffedc9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 67 (by decide) inv
  · have h : 0x3ffffffffffffffffedc9fffffffffffffff &&& row width120 keeps120 67 =
        0x3e7fef9ffbe7fef9fe8c9fffffffff3ff7ff := by decide +kernel
    rw [h]
    exact color120node199 F lin
  · have h : drop 0x3ffffffffffffffffedc9fffffffffffffff 67 = 0x3ffffffffffffffffed49fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node454 F lin

theorem color120node456 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffffffffffffdc9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 72 (by decide) inv
  · have h : 0x3fffffffffffffffffdc9fffffffffffffff &&& row width120 keeps120 72 =
        0x3fffbfffeffffb6ccd181ffffffedfffdfff := by decide +kernel
    rw [h]
    exact color120node174 F lin
  · have h : drop 0x3fffffffffffffffffdc9fffffffffffffff 72 = 0x3ffffffffffffffffedc9fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node455 F lin

theorem color120node457 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffffffffffffdd9fffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 64 (by decide) inv
  · have h : 0x3fffffffffffffffffdd9fffffffffffffff &&& row width120 keeps120 64 =
        0x3fe7eff9fbfe7eff9f919ffffffffff3f7ff := by decide +kernel
    rw [h]
    exact color120node149 F lin
  · have h : drop 0x3fffffffffffffffffdd9fffffffffffffff 64 = 0x3fffffffffffffffffdc9fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node456 F lin

theorem color120node458 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffffffffffffdddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 62 (by decide) inv
  · have h : 0x3fffffffffffffffffdddfffffffffffffff &&& row width120 keeps120 62 =
        0x3ffd5fff57ffd5fff54d5ffffffffffeafff := by decide +kernel
    rw [h]
    exact color120node122 F lin
  · have h : drop 0x3fffffffffffffffffdddfffffffffffffff 62 = 0x3fffffffffffffffffdd9fffffffffffffff := by decide +kernel
    rw [h]
    exact color120node457 F lin

theorem color120node459 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3ffffffffffffffffffddfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 69 (by decide) inv
  · have h : 0x3ffffffffffffffffffddfffffffffffffff &&& row width120 keeps120 69 =
        0x3b7fbedfefb7fbedfee15ffffffffdbfdfff := by decide +kernel
    rw [h]
    exact color120node91 F lin
  · have h : drop 0x3ffffffffffffffffffddfffffffffffffff 69 = 0x3fffffffffffffffffdddfffffffffffffff := by decide +kernel
    rw [h]
    exact color120node458 F lin

theorem color120node460 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffffffffffffffdfffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 65 (by decide) inv
  · have h : 0x3fffffffffffffffffffdfffffffffffffff &&& row width120 keeps120 65 =
        0x3fd7dff5f7fd7dff5f6a9fffffffffebefff := by decide +kernel
    rw [h]
    exact color120node62 F lin
  · have h : drop 0x3fffffffffffffffffffdfffffffffffffff 65 = 0x3ffffffffffffffffffddfffffffffffffff := by decide +kernel
    rw [h]
    exact color120node459 F lin

theorem color120node461 (F : Nat → Prop) (lin : Linear 13 F)
    (inv : Inv F active120 0x3fffffffffffffffffffffffffffffffffff) : Colourable 13 13 F := by

  apply colorBitSplit lin tab120 61 (by decide) inv
  · have h : 0x3fffffffffffffffffffffffffffffffffff &&& row width120 keeps120 61 =
        0x3ffe6fff9bffe6fff9b63fffffffffff37ff := by decide +kernel
    rw [h]
    exact color120node33 F lin
  · have h : drop 0x3fffffffffffffffffffffffffffffffffff 61 = 0x3fffffffffffffffffffdfffffffffffffff := by decide +kernel
    rw [h]
    exact color120node460 F lin

end EFLM33Root20
