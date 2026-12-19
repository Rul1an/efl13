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
namespace EFL13M33Three.TenCompact01P1036
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 770, 1036, 3073, 6146]
def xs : Array Nat := #[2068, 4116, 2084, 4132, 2116, 4164, 2180, 4228, 2308, 4356, 2564, 4612, 56, 2072, 4120, 2088, 4136, 1072, 2096, 4144, 5136, 5152, 5184, 5248, 5376, 5632]
tenPlans 0x2c01500a40510284141081820c08610284144061030038902281220890484222120888448122092028814 0x300540090044021010408104042011004800b00540090044021010408104042010c005002401100840410206100860428012008804202081020804300140090044021010408083041400900440210104060028012008804201800a004802201080600280120088028012007 0x1039567ba8c70ac9862b9213ca68ca81572bb160543429376520ca493bac138410 0x420d0d444d8ddd2d4a8dd9d3dd 0x9450bc71a82706a835cb9213c658c826a73b518b4930293c6b796540a15823c264 0x4d44d6d4ddddd03ddddd6d7dd2 0x37219a045861645b29a75832b096079413a8b3952670a261887154673158ba3b42 0xcccabccccccc8cccccdcccccbd 0x1652b80934c34579ba26a91245b7063829174a17638023a58514766793a804b512 0xaddddddcc7cd8cdcdcdc7cdcd0 0x1349065ba8270c8a342b921c465bac81572b5187b434b9376720950962cca38460 0x3d03dddd0d9cdddddc7dd9d6dd 0x195386702a43269ab7546a1254b70749a3185b28971042a36137586803a195b462 0xdcd9cccccc8cccccc4cc6cc0cc 0x197a46c0582730a4852b421306abc086a12b8b17493529376720c94935ac138760 0x9dd3cdbddb9bcbddd94b6c3bdb 0xa45c63b712c6ba78123921350b8c8a1502b01678a3429376b2c85c907a6438419 0x9ddddaddd99dddd3ddcd8dddd4 0x9034c65ba82103a7852b42b3c657c891a72b5107b6a439176b20c549a27c138460 0xdd0dd0d46dddcddd867d8cdd1d 0x946a0c3b18210ba786235273c09bcb81a729816754342935692a6540a75c138460 0x6a7dddb4ddddcdd3d455c7dddd 0x1a4506c3b8970459862b9213045bc683572b816b97342739ab2ac5a14750198460 0xaaddcdcadcddcd2a7adbdcdd3d 0x1039b7c6a82904a63bc742137cb8c581a72b81605a3409267b20c55892a1438460 0x4dddd6557d8dddd2d7dddddd47 0x3721a94508615a42b689495802ca0b1986a765234780172396ba47a75839014b52 0xdbddddccdd7dddddb78ddddbd0 0x1b940537a82965ca032b021c465ac381572b806b193459b76b2369c9a78018a460 0xdddc36cd4d2dddd44dd76d3dd4 0x1a37c65b492704a5862b4213c06bc891572bb10a583429376b70c24937ac138810 0xaddad0d6dd9bcddd84dddcd3dd 0x9a37b6c108270ca5832b2413609bac815749019b56345937627ac04b07aca28461 0xd4ddcd446dd1dd4b868ddbddd3 0x163b0ac745250ca7862b42130a8cac81572b8960143429376b20c54537ab138960 0x6bd6d7c4dcdddddd545bddd3d6 0x1058b936a72907a6c52b24c3a15bc841a76b5a60b23127346b20c549870c93846a 0xd4cdd645dddcddd3dd447d38db 0x17b2a30985432954ba68a81254b603876149b6a1375092468159a782346703b5a2 0xdc7ccccccccc7c5cc76cccccc0 0x7a4b063c582035a9842b9213c74ba581672b876019c429376b20c15904ab138865 0x9d1adadd59dcddd39ddbdc3d11 0x9054c6ab783703ab85264213c6abc283a19b81605ba4b9376270c549015c138462 0xd21dddd4d7dbcdd643dddcdd11 0x1a798620b3c705a9862b4213c98bc981a52b0168743452376b70c54907ac135469 0x4adad044dddbcd3d44dbdc3ddb 0xa46b0931782709c65b219213c6a8c281a53ba760843489376250cb4907ac238469 0x4d0dcdd4ddd7dd63b4ddc6dddb 0x16784a09235325796a848a1254b7035b69a1b792314025a68314868174a703b562 0xc6cdccccccccccc4c5ccccccc0 0x3a12760459819b6752a88652b3c90453b27638914570298a11a934876a46075b32 0xaa7dbdccdddddddddbbdbdddd0 0x9a3b5640182702a4863b9013642bc281576b817a943c09b76b709525ca9c138460 0xaddadddddd5ccd3ddd7dddccd1 0x1697084ab32734a9862bc91320ab0861472bb1625834c9376b70c55907ac138469 0xcddd4d55dddccdddd4ddcc40d6 0x3621a9045871a65728b095b370a80845317632b7498012764ab6516839491a5c32 0xccbcccccc0dd9dbcc9cc8ccccc 0x19640ac5b8275ca9468b46c3b0a89281a73b810b523459176670c52397ac138260 0xddd3ddd2233ddd63d27ddb8dd6 0x105967cb382704c9652b421356a9c861a72b0a87563429b7ab21c54037ac138460 0x4dd0cb4dddddd05dd4dd8dd3d5 0x1b7906c5a82705a9862b4c130269ac81b5268160b434593762a0c54937ac138410 0x4dbbb544ddddcddd95dbdb335d 0x1a79b3c548240ca5962b9216b05c5c843a6b81670437523960abc48172ac1b9760 0x7ad6d0d8dd94dd6ddbdaddd7dd 0x1b904635a8240ac7862b2713c06ac841a73bb169543957306b20c84927ac138415 0xd7ddc5dd0d9cddd38addc7dddb 0x1479c63ba82704a9862bb203c598c821a359b1605a3459136b78c54027ac128460 0x4d0dd53dd0dbcd55d4d3dcdddd 0x90365c7b1a270a813c2b42a3c69bc196a725b89754342937652a674b81a0138460 0x40000d44ddddc03b44ddcb83dc 0xba495601c82704c956219213c0b8c8a6512b0187563429376b20c54731a8a3c460 0x4aa3dddd47dd8d4dd47d8d33da 0x296c158a7b7a9862b3c104b358c530b7248184cba3a9076b72c54601ac4319962 0x924d3d8d65da4d9c79ddd5d13b 0xa965c4b8371c10892b53534b0286903472b8168cba4a9376b70c526a1c31459460 0xdddd02d6dd5ddadd7dc6d9d2d4 0x7406c9382a5ca0862b53120b8579843579b214bca93a9236b70c52601c414394b0 0x16db3ddd6dd816bdd9c8dda184 0x10b94675a8270689342b4213c69bc581a723018754bc29376420a50b695c138460 0xddddc5dddaddcbdd3ddddadd5d 0x1039567ba8c70ac9862b9213ca68ca81572bb160543429376520ca493bac138410 0xd20d0d7d4d8bdd2d4d5dd9dddd 0x1928a467035382764ba57a2105c803b9a64145391b70b1586832a72715a80463b2 0xdd996dccdd4dddd5bdd7d96d70 0x1928a467035382764ba57a2105c803b9a64145391b70b1586832a72715a80463b2 0xdd94ddccdd4dddddbdddd6dd7d 0x36219a045781b84529a67523b0ca0345a186b6924370a175878291381646b75b32 0xdd6dd4dcd0dd9dddddd4ad0dbd 0x3921a704586146782ab55a23b8c4039a17685b932470864915261a7136490b5832 0xddd7ddddd0dd9ddd8ddddddddd 0x1835692407a3625a7b90a62105c7047192589837b140b1738523466a8498a3c512 0xddd9dddd0dd48ddddd6d94d8db 0x37219a045861645b29a75832b096079413a8b3952670a261887154673158ba3b42 0xdddad4dcd0dd8dddddcddddc4d 0x37219a045861645b29a75832b096079413a8b3952670a261887154673158ba3b42 0xdddadddcddddddddd4ddddddbd 0x1479063ba82b0ac985232013c698c5894b6ab167543429376b20c501a75c138460 0x7ddd4ddddd8addd3d4ddcdddb5 0x1823a49056734865ab29972154c60761a3585962b41041938238b78703b67594a2 0xdddddddcddd0ddddd8ddbddddd 0x1495b630a8270a53862b2910cb6ac8a1573b0162b43429376978cb40a75c138410 0xd5dd3dd4bddaddddd4ddcddddd 0x163b57092a832796ba458a1245b70a5769144952631023876a134881639704b5a2 0xdddd09d8d0dddddcdcdddcdd9d 0x197a46c0582730a4852b421306abc086a12b8b17493529376720c94935ac138760 0x9ddddddddd8bddddd6dddd3dd5 0x1435067ba89704c9862b9213c05bca81572b816ab93259376b70c54932ac138460 0x424ddddd0d8cdd2ddddb6dddd6 0x1978b650a3250c79382b42831c7a9c8a632b016b54742a156b70c54c0799123468 0xddd6d0d4dcdddddd3d3dd9dddd 0x9034c65ba82103a7852b42b3c657c891a72b5107b6a439176b20c549a27c138460 0xdd0ddddd6d8ddddddddddcdd1d 0x946a0c3b18210ba786235273c09bcb81a729816754342935692a6540a75c138460 0x4a7ddddddd8dddddddd5d7ddbd 0x1094b235a8c70ca6832b4213ca68a581673b8960573479326b71a54902ac1b8409 0x9dddddd4dddddddddbdddddd5d 0x1a4506c3b8970459862b9213045bc683572b816b97342739ab2ac5a14750198460 0xadddddcddd8ddd2d7dddddddd6 0x16784a09235325796a848a1254b7035b69a1b792314025a68314868174a703b562 0xd6dd0dddc0dddcd4ddccd9dd9d 0x3621a9045871a65728b095b370a80845317632b7498012764ab6516839491a5c32 0x2dddddddcd2dddddcddddddd4d 0x19640ac5b8275ca9468b46c3b0a89281a73b810b523459176670c52397ac138260 0xddd3dddd2d4ddddddddddddd5d 0x195406cb78270ca9856b421306aca782c16b8160573459326b70c54937a2138bc0 0xd9dddddddd8ddddddddddd3dd5 0x105967cb382704c9652b421356a9c861a72b0a87563429b7ab21c54037ac138460 0x4dddddddddddd0dd9dddddddd5 0x90365c7b1a270a813c2b42a3c69bc196a725b89754342937652a674b81a0138460 0x8dddddddddddd0dd4dddd6dddd 0xa2b3c756094948b317561736b5a458a6230c609ab415a9270249b10437881b3672 0xd2dddddd0dcddddddddddddd1d
theorem inkColumns (i : Fin 26) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<26)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<26)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 26 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 26 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582799027384848,#[0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 22, 25, 24]⟩,
⟨3582863702569488,#[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 13, 14, 17, 18, 19, 21, 20, 22, 23, 24, 25]⟩,
⟨3582799279043088,#[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24]⟩,
⟨3582863451894288,#[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 22, 24, 25]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 26 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1036) (decoded [7, 193, 770, 3073, 6146])) (decoded [56, 1072, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [56, 1072, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5136, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 1036) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P1036
