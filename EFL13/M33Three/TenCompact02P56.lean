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
namespace EFL13M33Three.TenCompact02P56
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 56, 385, 770, 3073, 6146]
def xs : Array Nat := #[644, 1156, 2180, 4228, 1284, 2308, 4356, 1540, 2564, 4612, 5124, 1160, 2312, 4616, 1168, 2320, 4624, 1184, 2336, 4640, 1216, 2368, 4672, 1664, 2688, 4736, 5248, 5376, 5632]
tenPlans 0x1600a805202500a8034049012804c0910248094121048812424109082445012408a0430244112085048422210908284 0x300540090044021010408104042011004800b00540090044021010408104042010c0050024011008404102041010804302140090044021010408104021810a0048022010808203001400900440210104060028012008804202080e004802201080500240110060028012007 0x1b7409c3a8290ca4862b42137086a6c81952b8135075629472a70bcb90a1873465 0xdbbdacdd5d3d35d5d16dddd7ddbdc 0x5b791634a8243c798a2b20a3c6859a58401cb81b736269b307b04c5502a2837461 0x701ddd61addc0ddd2ddcdd965ddac 0x1079b6c5a8260ca9542bc41372b586481932b81ba072609c70b74c5832a1376519 0xd9d4addd3d5d5dda290d05d75da5d 0x1b735049a6270a65382c9412c658a6c81432b8950b74ba0376b1a3c702a1534869 0xd3d5d9892dddddda208ddddcd5d32 0x16490cb853273ca9852b9213c0b586581702b805b37432c67761ab5902a1c38469 0xaadda9c04ddd7ddddbd4dd744d6dd 0x1c34b650a8270c4985324213a685ba58197cb81b70626a9370b4ac5c739183b560 0xd9cd0d69ddbd95d7319d24465d4dc 0x39750461ab270c59a6214a162085b6938a12b81b30423cb675bca80970c8253469 0xc9dd5479d8b1ddcd2dcc0cd4d0ddd 0x96821b5a7414586723a365b4728a1a2508970724c3493716a8059310386ba45b2 0x39ccbccdbbdccdcdcdcc9c3adcbcb 0x1a4b067938240c6a927b5213c60989c817a2b81654754a237b094c7802a1bcc615 0x5adc6d6adddd45d3dbaddddd7db93 0x1479b530a82b0ca976459216c70a8a681532c81035442c937a27bc3b96519ac260 0x4ddb0ddddd7dd3ddd1d72d6ddd536 0x103946c5a8240c538a6b921a7685b6c81752b81b0472390670b7c49295a1833910 0x3dd4dcd3add37adadddd2d7754bda 0x1b285749306065297843348a251790a51b78416372a3b46970284bcc6581635ab2 0xcbcaacd9dddd9dddd6bcccaacccc9 0x1a3b46c05824a609852b9c132685b4581702b8a591723a9c70b74c5469a1233a60 0x9ddddd6d1cdd7d6d2dada9777dcdc 0x137056c9b4270ca9862b421c6085b9c81a32b81b5674920672ba305705a183941c 0xd335dd7ddd39d5ddddadd5adadbd6 0x167349c0a829bca486354213ba8706c8a9120b108545320676b20ca7125c51b463 0x5ddddc775d0dddddc8dd5ddd78add 0x1930bc75a8205c49862b421ac385ba786902b81573602a539327465ba09081946c 0x496d71c9d6dcd7dd31dddd6b6d317 0x5482673a191897a62b4a78024369153b7296025643c316a44897b5c08a5ab8572 0xcbbd5ddacb5dddddbdbcccb3bbdb9 0x197a5c04382740a9862b2463c085b6981a5cbc152b34381276b70a5942a153a469 0xda6dddd9d05ddd0301d7cd83ddb6d 0x16754ab038270c5986234213c58b0698125cb80a4b723a0676b14c57054183a469 0xd9d9d979ddacd4a3bddc3d532d5bc 0x1a74b6c508290ca58624401372856ac81932b8167b39305672b7ac4ab951839460 0xddbddc65dddd572321d7d5335d4d6 0x3a690b2158490c64872b4213c6750a8c7932b31650725ab47908a6540b1382196c 0xddddd8c1d78c15d5db86d59bdd6dd 0x50394271a8c70c14392b9253468cbac81756b81b53462a0970b7ac5c56a3241460 0xd0d4dd2d3dddddadddd66ddd2dbdd 0x1a0b46759c275ca9862b4293c0b5836719c8b81970a0521372ba4c546ba1a37560 0xaddda6ddd0dcd6dd0bd8dddd2339d 0x19704265a8c70ca9862b42135a86b568c932b8b9713032bc7147ac5072a1839460 0xd09da1dd0d45d6daddddd434645cd 0x74a6c1582b3c09836b121206b58a983742bc51bc70329674b80c54937a21c49560 0xd40ad3aaddd0a95aa7dddd6d3d8ad 0xc95671382b43a0826b546b20457c89037248b5784c2a9136bbc854901ac73a9160 0xdad0dd17a5d2dd1dddadacadad4cd 0x79a6c1582b3c49830b127b063584281962b3542c73aa9376b70c54848ab1699560 0xad0cd0ddad0dad5a104dd7daac6dd 0x1079ca3568290c5487234218c675a692183cb41705a3ba8676b09c5925a123b410 0x4bdd0d7d3ddb5cddcdd7d48ddd6dd 0x1c7064b9a82b06c98724291376850a98153c48152b703a5b76b7ac5c02a1306419 0xdcd6dddddd54ddd3dd5dd2d3ddddb 0x197406c3a8270ca4652b42b3560a8658a912b81b057c174692b79a5803412a3b6c 0xd9b53ddd37913cdd9dddd44daddd2 0x173b546ca8290ca356244216c085ba689257b4187362380c70a7bc5ba271539460 0x3dddd1ddd95dddddd1dd7ddd2dddc 0x6a3940b758240c598a137213c685b4c8192ab81a507230a676b745c4025183b369 0xd9dcddddd1d9dc05c9ddd5dd2ddd6 0x1079b6c5a8260ca9542bc41372b586481932b81ba072609c70b74c5832a1376519 0xd4d4addd3ddd5cddd90d05dd5da5d 0x39750461ab270c59a6214a162085b6938a12b81b30423cb675bca80970c8253469 0xd9dd5479d8b17dc72dcd05d4d0ddd 0x39750461ab270c59a6214a162085b6938a12b81b30423cb675bca80970c8253469 0xdddd5dddddd17dd7dddddcddd0ddd 0x96821b5a7414586723a365b4728a1a2508970724c3493716a8059310386ba45b2 0x39cdbdcdc6dcd9c69dcdbc3adcdcb 0x14b69052a7304872635a32657a1980572698a1497c334820aa1869b01b85494672 0xddddcddddc9dddbbddcddddabdcdd 0x1640b529a8c9ac50862b2b13c085a6c90753b87153229a0676814caba571239460 0xddd4ddd734444c4dcd7d3ddddddd3 0x1640b529a8c9ac50862b2b13c085a6c90753b87153229a0676814caba571239460 0xdddddddd34dd7c4ddd7d3dddddddc 0x1073459ca8b90ca3852b2417c685b6b81a3c521b957938c6760bac4725a4239460 0x20dd0dddd98ddd1dd1ddddd7d6ddd 0x5482673a191897a62b4a78024369153b7296025643c316a44897b5c08a5ab8572 0xdcdd5ddadb5dd9ddddcdcccdbbdd9 0x197a5c04382740a9862b2463c085b6981a5cbc152b34381276b70a5942a153a469 0xddddddd9dd5d7d0dddddcd8dddd6d 0x19704265a8c70ca9862b42135a86b568c932b8b9713032bc7147ac5072a1839460 0xddddaddd0d4dddd3ddddd4dd64dcd 0x3a19458620b5981c6ba2420693c8b56a2c3b8304a618b295a14b3925a0c9104816 0x17ddd07cd747d877d0d777cd1cddd 0x3a19458620b5981c6ba2420693c8b56a2c3b8304a618b295a14b3925a0c9104816 0x1dddddd0ddddc87dd0ddddcdd7ddd 0x650ab7931c897ca5328b613c2ba7821ab5c936359b00c75291896b26a071ca3705 0x44dd1d4404dd4dd4ddddd4dd72dd8 0xc9ab10436271879236b4c386074ba42b79306c860213b4a67ac97141928ab2c803 0x598d5255d5dd5085d52d0ddd55580 0xc239ba5071416b9403a5c709a453b1a2b7985c53a40725348861c3bc749928206a 0xd2dddddd0dd60bddddddd8ddd1ddd 0x25863ba79c4a7895c4632c46793b8ab06c5432905b7a58c064382c7283960ba405 0xdddd7d1dddd7d419d1ddd1ddd00dd 0xa1b7408c6958427390b634b7c65a9c165a982a5183bc69058ab8149703b451c147 0xdddd7d0ddd1ddd2dd0ddd3ddd2d2d 0x79b25ac8430a2c84193b514780bc38913ac7475b39a32ca1b9b286c74a52515189 0x61dd0dd4d6026646dddd06ddd1dd0 0xb7c35169848b4523967092165c43846c25390b2375c9b81778394a0ba5c172b16 0xdd2dddddd1ddd4ddddddd0aaaa1dd 0x97582ca104b5bc4280a33bca124980194c87234295109ab85581b37307c5b4c29a 0xd77d16660a6d676ddd6d76ddd2ddd 0x72b398a654c61439bc2039ab5187468a957c47c18b242b65c73162548039a2a39b 0xdddddd0dddddd80dddddd3ddd1ddd 0x42617c9a3b8c8361b2703687490abc2b0749aba7894934ac1802634c2a53568617 0xd2dd5dddd6ddddddd05d91ddd5ddd 0x84213ac059637295ba645b2c69a874109b83c83069c4a5c0618269b35241c2b01a 0xdbdd1dddddddddddddd2ddddddd0d 0x1508734ba963c5b6240a7c9ba2416a52b96481473b6a6c3248195c75c3907a72cb 0xdddddd3d0dddddddddddd1ddd2ddd 0xa865c274312354ac8b650c4167b81b74a60c8ba3c46723a9851230056b1c48257 0xddddddddd2d1dddddd3ddddddddd0
theorem inkColumns (i : Fin 29) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<29)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 29 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 6 matrix strips i=true := by
  change Fin 29 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨2121695695811073,#[10, 9, 6, 3, 8, 5, 2, 7, 4, 1, 0, 13, 12, 11, 19, 18, 17, 16, 15, 14, 22, 21, 20, 28, 27, 26, 25, 24, 23]⟩,
⟨3582863702446608,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
⟨2682583528059408,#[10, 1, 4, 7, 2, 5, 8, 3, 6, 9, 0, 11, 12, 13, 17, 18, 19, 14, 15, 16, 20, 21, 22, 26, 27, 28, 23, 24, 25]⟩,
⟨3021975871304193,#[0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 13, 12, 11, 16, 15, 14, 19, 18, 17, 22, 21, 20, 25, 24, 23, 28, 27, 26]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 6 5 matrix strips ops i := by
  change Fin 29 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 6 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 56) (decoded [7, 385, 770, 3073, 6146])) (decoded [644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 56) (decoded [7, 385, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact02P56
