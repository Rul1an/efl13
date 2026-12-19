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
namespace EFL13M33Three.TenCompact02P28
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 28, 385, 770, 3073, 6146]
def xs : Array Nat := #[2180, 1284, 4356, 2564, 1160, 4616, 1168, 4624, 1184, 4640, 1216, 4672, 1664, 4736, 5248, 5632, 644, 5124, 1156, 4612, 4228, 1540, 104, 112, 2312, 2320, 2336, 2368, 2688, 5376, 100, 2308]
tenPlans 0x4820192a00a804a0248122090803801a0c090849021212808284b00520250068092013024404a090812424104885024410a08884 0x300540090044021010408104042011004800b00540090044021010408104042010c0050024011008404102041010804302140090044021010408104021810a0048022010808203001400900440210104060028012008804202080c005002401100840380120088028012007 0x1b76542038c70c4985ab4213c68a9a681925b81375429a0370b76c54b75ac83460 0xd6b693dddd5dd1a3d5dddddc9130ddd3 0x174306c9a82c0a958623a213908b69681532b4157b62ba5c7ab74c940723138460 0xaaddd87bd0a8ddbc4dddd3cd5dd8d8d3 0x1749b630c8295ca0862b2613ca85ba68193cb81570450c9372b79c44b79a123460 0xb2dddd72dd2ddd567d42ddd00ddddd43 0x196405cba87b0c598624421a37850ac2157398150374ba627680bc34902ac32456 0x7d2d9d63ddd28dd369dc2dd3b1d63ddd 0x5a43b6c078140ca9832b92735680bac81752b81b9072351460ba5c74962ac82469 0x7d201ddd4ddd20ad9dd96dd7ddd1ddda 0x1a790cb853203c59872b4213c685b68a1902b4150b727a9636b78054302ac53469 0xdda5d8dd4d46d1dd4dddcdd7dd59d376 0x1b729435a8c70ca9832b401ac98526c81a32b819754320b656b70c5407bac82463 0x4dbddd356d56d6dddd94d3dd5dd1ddd6 0x1a9b4570382b0ca985244213c68506c8175ba813907652937ba72c44a026cb3419 0x40a0d35ddbdddda39dcddd9ddd39dd73 0x1935b6c0a8250ca9862bc213680aba621754b814b360347c9a587c49b257123460 0xdd9d94d3ab4d8ddd9ddddddd74d745dd 0x1b3906a278c90ca4572b421c0685a6c81952b4180a7325b977b0a9549cb3138460 0xbdbad5dddd48dd5d4dddd3add65ddd56 0x4675c0b3a82b0ca896239213c845064b1532c8137ba2705696a74c54805ac29167 0xddda197ddddd8ddd71ddd317ddaddda3 0x1a730625b84b0ca986234213c0856a68193bc8197044329c70b72c5457ba183469 0x40d5dd6ddd5cd5db7ddddd2d9ddd0d5d 0x5b3746c9a2170ca9862b4a13620586c8175ab815039035967ab74c24b72913c460 0xbdbd1dd3add23ddddbdc8ddd92d9d29b 0x17345609b8c90ca4862b42136a8c59c81572b81b7052309679ba7c545a27183460 0x592adc7ddd4d2dd6ddd46dddd0ddd4db 0x1079b6c5a8260ca9542bc41372b586481932b81ba072609c70b74c58432a637519 0x709ad5d2dd5dd50ddd4dd3dd5da90d5a 0x195367c80b2b0ca98643421870a56acb1972684b56703b247621ac54902ac37b39 0xd63d9d5dddd4d5dd495cdd538d5d3ddd 0x1073b654a8270ca4862ba423c96589c81532b8120579670457ab0c5b930ac23416 0xbdddddd5d7adddd4dbcd63dd4d7dddda 0x1a74b6c503273c59842b42139685ba681952b0167384329c72b70c50b45a183469 0xbdd696ddd7dd7cdcdadd8dcd9d08d85d 0x3579b6c0a8240c59862b9ac3b80716481532a8127b323a1670b74c545a97c23460 0xda501d7ddd2dd65ddd49d2cdddd0bdd5 0x1a73b6c908290ca4852bc0137685b6481a32b8152b72305c90b7ac54962a137a60 0x7dad4dddb92ddd5ddd44d2d796ddd3dd 0x5743962ba8c40ca3867b92103a85bac81352b810947450b67b52ac97c46a182360 0xbddd1d9d7dddd6d271dc6d134ddd235d 0x1c34b650a8270c4985324213a685ba58197cb81b70626a9370b4ac542739183560 0x67909b53dd4ddd9cdcdd6ddd9d7d2454 0x5673cb4908270ca9361b4213c0a5b6981a32b4a85b762b8370274c57569ac83460 0xddd098d1dd5dd58dd1c9d11da0d82dda 0x173506b9ac290c34862b4a13c0b586c81752b80923725a9677b1ac54032a853460 0xbddd4dddd724d6dd4dd482dd9dabd4db 0x175406c8a9240389765b9c1352860ac81732b91806746ab372b7ac5490bac93218 0xb0bcd3d5dd635dd2dd5d6dd5523b2ddd 0x173640b5a8240ca9825b9213c685b56814c2b814937250b376b74c53092a187490 0xbdd6ddd3d7addddd7dd9dddcd0cddda3 0x195b4672a8c70a59862c2413c085bc681734b819507cba9370b72a54562a193460 0xadd0d3624da3dd9d9dd2ddddd0ad4dd3 0x1475b6c908270c5986ab9a136085b6c41a523419b37803267257acb4b35ac28460 0xddadd8d3d72d8d4dddb9dd7dadd128dd 0x197346c0a8270ca9862b42106a85b9681532b81b704209b373b7ac4457a9c23460 0x4d3a5d6dd5ddd356dddcddcd5da1dd53 0x1a345b79c8270c69852b4293c685b6c81752b815b374b10370276ac3942aa84460 0xd6aa9dd30dddd9d2aad9dddd91d0ddd3 0x1054b639a82703a4862c9613ca85ba681432b81b7502509379b7ac52076a183469 0xcd4ddbd2d02dd4d6ddcdd2dc5dddc46c 0x172406c5a89c0359862b42136085b6c81957b81570c43a9670b7ac54b29a123460 0xb2dd9d7dd74ddddddd2d2ddddaa9749b 0x197356c0a8240c79852320137685b648195ab81b742c3b0692a74054905a18336c 0xdd9d9b5d2dad7d9add42dccddddd3d56 0x149ab5c208720c5986ba79136085b6c83452b80573420a7394ba6c19172ac83460 0x47addd73bddbddddd4dcdd36daddadd3 0x16b043c958230c59862b941a2085b6c815327815ab76320a90b74c54967a18c460 0x7ddd9da2bd9adddad7bcddbdd7add77a 0x3b7456c0a8270c69812b4203a6859ac81952b81b7064321972b70c549760c53461 0xddd695dddd49dddddbdc6d1a9dd1d45b 0x1430b975a827065483cb9213c6850ac81754b81b93723a0676b7ac54902a180469 0xd04d4d9cddd63dd6d4c9dddddadd2d5d 0x1a34059268706524798328b3674150cb81a7512367a7a83941a0689524cbb349c2 0xadc6cd9dd1ddd9c9dbccbd96ddddddcd 0x10b34679a85b3ca986274213ca8569681052c815704035bc7a27bc4496b2183460 0x4a2ad560dddc29d2dddddd7dbdad7dda 0x197046c5a3270ca4362b421360bc86581932b31b75a9820672a70c5495a0138469 0xdd9a4dd5d7c47cddddd58dcdddadddab 0x1a490635bc240ca9782b7213c06583c819a2b8167044b65722b7ac54905a1ac439 0xb0add6dc2d57dddd7ddd83db5ddd6d5d 0x5479063bac270ca986239213c0b58ac85136b8175044695272a7bc5410ba823461 0x40dd1d6ddd6d7dd241dd83d67ddbddda 0x5a7306c148b90ca3862b471260b5c6c81932a81b5044329670b7a9545927ca3860 0xdaad1dd2dd5d258dddddddd39ddbb3db 0x1a7048c5b3270ca6892b92140685c65c1a32483b7549320672b71a04975ac31469 0x4da53d95ddd6dd3d9ddb8dd3ddb100db 0x1a4b5670c8270ca9862b12934cb506c89752b41a9070381675274cab6021a53489 0xcddad8ddbdddd682a9dddd9d48d9d85b 0x1a79b6c4382704a968234b13268c56c81952b815ac70329674b7ac57b09a13ca64 0x3d9cd5d2d4dbddddadd4d0dddd3939bd 0x17c80b59a4240ba986239213ca85b68a1752bc1953743b9676278c54b02a138469 0xb0dddd5dd7d645d2d0ddddddcddd34da 0x1940b675a8270c69842b2413c0856ac83716b81693704a937ab72c5250b1c83069 0xbad5ddd3dd53d5dd9bc24d3d5adddd53 0x314b6079a8270c91862b62a3c48505c81732b4a90672b50376b74c53502aca8416 0xd419a8ddddd8da5dd1cadd4b9da8a8dd 0x1973b045a8240c59832b5012c687a4689a32b81b756a320c96b73c50152a489b60 0x6d369d72d7dcd7dcdb61dd73ddddd6dd 0x9b540671a8270c34852bca13968546491732b9852b7a2856c0b712c4c3ba9a3160 0xdddddddd002d8dddc0dd5dd2ddadada6 0x147356c2a89b0ca9862392136785a6c81532481ba5723b0675074ca49a27183460 0x7d0a9dd50dddbddcd4d9bdddddb0dddd 0x50764cb1a8290ca4862b4a13c285b9c81562b81573423056769b7054702ac83401 0xdd0a1d729ddd36dd7ddddddddda13ddb 0x1074b652a8940ca7862b9213c765a6451a32c8195079305c70bc4824b62a193470 0xbdddd9cddddc8d82dbbddd7ddd36b3da 0x19385c76b4270c298a4b2413c085b6c8195ab0152a74389676b70a54029a15326c 0xb29d95ddbdad469adadddd7dddddd8d6 0x1073459ca8b90ca3852b2417c685b6b81a3c521b957938c6760bac47025a123460 0x7200d8ddddd6dddd204ddd93dd7dd3d6 0x1a74b6c508290ca58624401372856ac81932b8167b39305672b7ac44ab95c83460 0x3ddd5d72dd5d7dd6dbdc6ddd5231d354 0x1a6890c3b4270c34862b42136985ba891732b4630572ba0675b1ac82709ac85463 0xbdd5ddd5d75dd558dd5cddcd7dd0d7dd 0x1b3946c0a8290ca4863b401c7a856ac81567b516724928b075b7230403ba92341c 0xbdbdd873d5dd7d5d3d3dddd25ddd78da 0x1a495037b8273c8905ab1264c3859ac85926b41803729a0376b7ac3412bac28460 0xbddddd5d67dd4dddd6c10ddd76d06d5b 0x1a73602958b40ca9362b9213087cb6481532c815b0a2c0b5767a4c54879a132490 0xddda95dddd9dd5cda649d3ddddddb3d5 0x176340c8a9240ca9762b961a02bc8ac18732b8459072305676b73c549a21153460 0xbd3dd5d2bd545d5d5d49ddd3dddd5ddb 0x175046c9a8240ca9862b6a1390b589c81432b81b7532350670b74c526a57c3a410 0x34dadd72dd2ddd7d7ddcd2d9ddab73db 0x1b750698ac2709a4853b2013c68a9a4819b5c813726962537a072c54072b1b3460 0xbdbd4dd2ad53dd43db446ddcdddddc4b 0x74a6318c2b0c05832b9193567a80281762bc34bc70929076ba4c5985143b31946a 0x1dddd2dadaddddbc45a1ddddda55d9d8 0x167b4530ac2b0ca786234913c28506381952c81573a2b50676a4bc94902a183b64 0xd0ddddcdddd97ddddddd8ddcdd7ddda9 0x1a7346b908270ca9824b24130685ba68c514b8057b65309c71b72c44279aa83560 0xddd6952c1d9cdc5dddddddcd51d9339b 0x1a9b4570382b0ca985244213c68506c8175ba813907652937ba72c44a026cb3419 0xd0a0d35ddbddd1a39dcddd9dd1dddd53 0x107b4639a82b0c79862a921ac7856ac815b2481503726a530b374c54907ac81469 0xdddd956dbdddd1d3d4cd6d3dddd1dddd 0x5a9317c64824ac63802b21903785b6c81534b85b20745ab376ba2c14702ac83169 0xd6ad9dd999d1ddaddddd70dddd99dd1d 0x1a6340c958270c64832b9b135684c5b81732481620723a9579b7ca54b02a180469 0xada04dcad7dd6daddddd62cdddddad45 0x5743962ba8c40ca3867b92103a85bac81352b810947450b67b52ac97c46a182360 0xbdddddcd7d9ddddddddd6d13dddddddd 0x1c34b650a8270c4985324213a685ba58197cb81b70626a9370b4ac542739183560 0xd7dd9ddddd4bdddddddddddddd7d2d5d 0x16790b54a8290c64837b4217c085a6831952b41053753abc2920a8c624ba178460 0xd9ddd85c69dcdd6cdd7d3773ddab28d6 0x16740ac9b8270c54a62b95c31b8a4268453cb893706b2a1376270c5897b0403569 0xddddddcddda3ddddddddddd2dddddddd 0x1054b639a82703a4862c9613ca85ba681432b81b7502509379b7ac52076a183469 0xdd4dddddd02bddddddddd2d45dddcd6d 0x1b285749306065297843348a251790a51b78416372a3b46970284bca9658c63ab2 0xddba9ddd00d5ddbdddddddcc9dd6dddd 0x149ab5c208720c5986ba79136085b6c83452b80573420a7394ba6c19172ac83460 0xddaddd7dbddd9dddd4dddd36d19daddd 0x1b7943c2a8570ca4862b42196085a368195ab81ba072359c757b6c04702a183469 0xdddddddcdd4dddddddddddc3dddddddd 0x1a34059268706524798328b3674150cb81a7512367a7a83941a0689524cbb349c2 0xdddcddd5d0dddddddbddbd96dddddddd 0x1a4b5670c8270ca9862b12934cb506c89752b41a9070381675274cab6021a53489 0xddddddd3bd1dd6dddddddd9dddd9dddd 0x314b6079a8270c91862b62a3c48505c81732b4a90672b50376b74c53502aca8416 0xd41ddddddd9ddd1dddcddd4bddddd8d9 0x1973b045a8240c59832b5012c687a4689a32b81b756a320c96b73c50152a489b60 0xdd9ddddddddddddcdddddd73dddddddd 0x9b540671a8270c34852bca13968546491732b9852b7a2856c0b712c4c3ba9a3160 0xddddddddd0cddddddddd5dd2dddddddd 0x1c38479526a0798263542739ba65405649a181526430a2b96143a8b80753cb7792 0xddd7cdddd11ddddddcddddddddddddd8 0x3b97a4c0265a58b6427c497316c52a073c62b306541c2459659ab12b9a07371b04 0xddd00d2d88ddddddddddddd1ddddddd9 0x3417ca98205c214756983069257a8c08645973549a6b17825c14326307a8c02614 0xdddadbddd0adbddddddddd61dddddddd 0xa2bc68574938794c25364a31795cb85a1263975b62498a1bc43b762c9a3684b7a5 0xdddddddd00cdddddd2dddd1ddddddddb 0xa370946b5c8bc82543674967c81026b3298a54c5a32a3705882b6190ab71456973 0xd8d1dddd0d0ddddddddddd2cdddddddd 0x741a0592c6b90c24ba53b63a15720942536ca7320b596cab50b876c74ac3916324 0xdddd4dddd0dd8dddddddddd1dddd8d8d
theorem inkColumns (i : Fin 32) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<32)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<32)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 32 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 32 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863687762448,#[0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 22, 25, 24, 27, 26, 28, 29, 30, 31]⟩,
⟨2682583529042448,#[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 12, 13, 17, 16, 18, 19, 21, 20, 22, 23, 24, 25, 26, 27, 29, 28, 30, 31]⟩,
⟨3021975871304193,#[3, 2, 1, 0, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 19, 18, 21, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
⟨3582863687823888,#[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 26, 28, 29, 30, 31]⟩,
⟨3582863703491088,#[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 22, 25, 24, 26, 27, 28, 29, 30, 31]⟩,
⟨2121695696794113,#[2, 3, 0, 1, 5, 4, 7, 6, 9, 8, 11, 10, 15, 14, 13, 12, 17, 16, 19, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 28, 30, 31]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 32 at i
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 28) (decoded [7, 385, 770, 3073, 6146])) (decoded [100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 28) (decoded [7, 385, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact02P28
