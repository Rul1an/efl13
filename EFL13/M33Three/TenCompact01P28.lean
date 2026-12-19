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
namespace EFL13M33Three.TenCompact01P28
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 28, 193, 770, 3073, 6146]
def xs : Array Nat := #[1060, 2084, 4132, 1092, 2116, 4164, 1156, 2180, 4228, 1284, 2308, 4356, 1540, 2564, 4612, 5124, 1064, 2088, 4136, 5128, 1072, 2096, 4144, 5136, 5152, 5184, 5248, 5376, 5632]
tenPlans 0x1600a805202881420a0840c1060430a0440a1050428a0248114086048822410a0908444212120888442224091048424 0x300540090044021010408104042011004800b00540090044021010408104042010c0050024011008404102041010804302140090044021010408104021800a0048022010808204041820a00480220108082030014009004402100c005002401100840380120088028012007 0x1075a632b8c704c9852b4213c689bc581a36b816ba73429630b07c549570138452 0x40addd4ddd9dd9d64d49a3ddaada5 0x19c4076ba8570ca8362b4213c085ba86157235987b61429376b20c545a79138460 0x92d36dd40ad5dd2b44d6dbddd3d3a 0x1a40b9c5387937a6502b021386b57c681972b819b543432c79270c5460baa38416 0x42dac6c44d6d8d235d44dd5dbcddd 0x1054763ba82746b905239213c685ac8a1072b018a5734293a6b70c54967a138460 0x94ddcbd54d9dddd494ddda589ddd5 0x1a29b430587905a68c2b4213c6b78c896573b017ba63c92356b702541a25938460 0xaddac004d5d8ddd3464dd474ddddd 0x1349065ba8270c8a342b921c4685bac81572b5187b434b9376720950962cc38460 0x3d03dddd0a59d3dddddd7ddd9dd6d 0x1a3906c5b82c04a9862b92137085bc581a72b810756346c379b20c54932a138460 0x4ad67d4d4dcdd44d4db67bddddd35 0x1a7c0654982904a7652b4213c785b9c81652bb18a763429376920c50b37a138460 0xad03dd4d0dbddddd4d468d5dcd33d 0x1a69b750482c04a8365b42136985bc891a72b0187b63425376b20c54907a138269 0xdad3d0ddddd9dd324d45d77cd3d30 0x1a7906c2b857345c8a2b421306859cb815069816b50342937ab0a954937ac38462 0x4ad3cd4ddbd9dad64d0ddddd9d3d5 0x1a49c670582705a4362b96130b852c681572b018ab439b2378270c5496ac138460 0x4dc3dbdd4d59dd3d99d4dd5dccd35 0x1a9706c3b8270ca98b2642130685b3c81572b81605b9429376b20c54937a1a8460 0xaadacd44dddd9596444ddd5d9cd35 0x1798063ba42907ca862ba413c0852c281573b612a09345937b079c54b67a138460 0xddd6cbd4ddddb543a8b5dddcadd86 0x1097623ba8570ca9842b4213c68596c81572b815ab4342957bb70ca0967a138460 0x400dcbd4dadddd9da4dddadc95d6d 0x1435067ba89704c9862b9213c086bca81572b816ab93259376b70c54932a138460 0x4244cddd0addd42d6d4ddbdcaad3d 0x1978b650a3250c79382b42831cb6a9c8a632b016b54742a156b70c54c079923468 0x7d9ddc44ddcdddddd34d3ddcdddd0 0x1a7906cb582965ca402b42137685bca83592b8167043429376027c58b9a113a460 0x4a03cdd8dd5dddd6d4bddb56bcdd5 0x1a34965b082740c926ab9213c0b58c581a76b81695a3402376b72ca4837a138460 0xd4a6cd5d4dd8ddd464b27bdcd5d3d 0x1a39b6c50829647a802b421306b58c0b9a725816b5734593a6278c94a371138460 0x4addcd4dddddbd864747ddd6ccd3d 0x1a3846cb072709a3852b9210b6854c5812764b160543c293865742a4937aa38b60 0xaaddcdd4dd9dd5db974d7dd9bdcd3 0x1a390642b85704a9862562130b845c981572b816057345c3b6b70ca9c37aa38960 0xa9dddd2d9dcccddd67dddbd6ccd3d 0x1a34b6c598270bc9865346123b809c5817a2b815a293402376b30ca9762a108465 0xddadc5dddd7dd0d2ddb07adddcddd 0xb3795a60182904a786236218c574ac891ba25b107563c29376320b54b57ac38460 0x3dddc04dddd8b4d348ddda4ad4d5d 0x12a8463059b90ca4872b4613cb8579681572c01a2b43259378ba0c549627138460 0xadddc00ddddddddbd8d57bd9d336d 0x1c39465ab82706a49b23941306a58cb81572421705a35c9376b70ca4862a138460 0xdddd0ddddbd8dddd28d48dddcdd3d 0x1a3406c5b82c07a9862b921360845c681a72b810b59345937bb70c24937a138460 0x9adaddd4db92ddd549dd7d765dd36 0x9a3406cb582706a8532b42130685bc891a76b5180b93429376b70c54937a128460 0xda1acdd46ddd9ddd44d27bddccddd 0x1a3406c5b8270ca9832b4b130985c9581a72b816057342c396b70c24937a1b8460 0xdadad954dd9ddddd47dd9bddd5dd5 0x1c395640b82706a9542b42130685ac8a1572bb18a5434c9376b70c52967a138469 0xd9dddddddbdd9d30dddd7dd8c3d30 0x1a394620b8c70ac4532b4213c6859c981572bb18754320a376b90c54967a1b8460 0xaddad023dbd9d53dd9dd7d5dd3d6d 0x1c390657b82704a9352b42136085ac581672bb17a563429376b20c74908a138469 0x49cdcd4ddbdd9d3d486d8dddc5d3d 0x1a3076c8b5270ac9862b42135086bc681a729816957340b39ab70c52937a135460 0x4ddacd44dd9d9d5b444d5d9ddc43d 0x1a690754b8293ca6872b4713c6852ac82579b816b52349236bb90c50147aa38460 0xdd0acdd00bddddd3ddd7dd57d334d 0x1a395607b8290ca7862b4713c0852ac81572b816b543429376b20954937a138460 0x4dd6ca44dbdddddd64cddbd6ddd3c 0x109456cab8790ca5832b42135786cac81673b8160593429376b20c94907a158462 0xd203dad4dbdddd3d44bd57dd5ddd5 0x1a795230b8c70ca98b239613c2850a861c52b012574346937bb70c54907aa38469 0x46dadd444bddcdd3d844dd18dddd5 0x1a345960b8290ca6357b7013c68529c81a24b21a7563489376b20c549275138460 0x74dacd044bdddd3458bd7bd9d3d3d 0x7a4b063c582035a9842b9213c746ba581672b876019c429376b20c15904aa38865 0x9d1adddd559dc843d9dddbddc33dd 0x5a7046c9382c07a4862b4b1302798c391586b816a543520b76b70c2493a7138460 0xab16ddddddd9dddd6dd9dd98ddd35 0x1a798620b3c705a9862b4213c986bc981a52b0168743452376b70c54907a135469 0x4adad044ddddd53d644d8bddcd380 0x1b3056c9482c4379862b64132085ac081572b816a5794923a6b7ac54037a138b60 0xdbbddbddddd0ddd467b4abd6dddd5 0x19640ac5b8275ca9468b46c3b0a589281a73b810b523459176670c52397a438260 0xddd3ddd22933dd63dd227adabd8dd 0x1a7946c038270ca4862b98530bc46ac81542b0152763961b72270c54937aa38860 0xdd5adbcdbdd9dddd2db48d5dbdd3d 0x1a3956c0b82704a9862b421c5b869c681572b816a5734273c0b203a4907a138465 0x3dddd04ddddddddd47bddbdd33dd0 0x196057cba8270ca9862b4213b085cac81572b8167b43409376a20c545329138460 0x49d3dd44dad5dd6dd445dbddb633d 0x1a3946c058279a54862b14936b8c2c8a0572b0157b63c2a3767205b4139a938460 0xddddd0ddbadddaddd8a44bd845d3d 0x103946cba8270ac9845b4213568cac581a76b8160b43039276b74a52904a138069 0xd9dd5bd25ddd9dd6d5d27bdd2cdd5 0x1a7489cb36250ca6832b4213067989c815a2b31605a8459b76b20c54932a1a7460 0xddda0bd4ddd97d6d44bdd7dddcddd 0x1a39b670582708a9562b6213cb859c851a72b5167b43409376b20ca4a389158460 0x4addc0444dd2dadd6444dad8cdd3d 0x147b36a0c89530a92cb69213c68abc0815a2b816374a259476b70c5493871a8360 0x42d4d004dddddd269b4dd77d9addd 0xba495601c82704c956219213c0b58c8a6512b0187563429376b20c54731aa3c460 0x4aa3dddd4d7ddd4ddd467dd8dd33d 0x1094563ba8290c7a862b4213ca85bac81572b8150673409ba6b70c52967a138450 0xddd6ddd4cd3dcd9d4db7d3dcdd3d6 0x1bc40967a8290ca6835b4213c68579281a76b8175ba3459376b20c54932a1b8460 0xdd0dddd4ddddc5dd4dd2d7d9dd3dd 0x1075a632b8c704c9852b4213c689bc581a36b816ba73429630b07c549570138452 0xddaddd4dc09dc0d0dd49a3ddadddd 0x1a40b9c5387937a6502b021386b57c681972b819b543432c79270c5460baa38416 0xaaddd6c44ddd8d2ddd44dd19ddddd 0x36219a045781b84529a67523b094a0345a186b6924370a17587829138164c75b32 0xcc6dd6dddd0d8ddbddddd6dadd0db 0x3a1296054871cb8752a4962430875073a425645913a801a63c2b19887b64c73b52 0xdddddddddd0ddd1ddddddddd9dddb 0x1a394650b82b0a5486234283c9157cb81572901b7543c2a376720b54963acb8460 0xaddddd0dddd8ddddd9dd77dd9ddd6 0x1b304695a82704a9862b4213c0859cb81a72981675a352937672bca4035a138460 0xdbdddbdddd9dcddd4d4a4dd6cd93d 0x1054763ba82746b905239213c685ac8a1072b018a5734293a6b70c54967a138460 0x9ddddbdd4dddcddddddbdad8ddddd 0x1a64c935b72709a2c64b9213b0854c381a72bb187a635792866b0ca4902a138569 0xddddd0dcd83cdddd5dd588d7dc3d5 0x1a29b430587905a68c2b4213c6b78c896573b017ba63c92356b702541a25938460 0xdddadd0dddd8cdddddddd4d4ddddc 0x841056cba92704c1a623921360b5ac283a74bb9875a3a09376b50c249251138460 0xdd4dddcdddd9dddddddddddddddd6 0x1a64073b582705c986ab9613c085bc381a72b8127ba3459276a50c249670138469 0x94adddb4cd9dcddddddd0dddb33bd 0x1349065ba8270c8a342b921c4685bac81572b5187b434b9376720950962cc38460 0x3ddddddd0dd9ddddddddddddadddd 0x362179504a817956a2b434279805a0b845196852a3b7063a191b234780b3c14652 0xddcddddd9ddd9daddddbdddd6dd0d 0x1978b650a3250c79382b42831cb6a9c8a632b016b54742a156b70c54c079923468 0xddddd0ddddcddd7ddd4ddddddddd1 0x1c390657b82704a9352b42136085ac581672bb17a563429376b20c74908a138469 0xddcddd4ddddd9daddddddddaddd3d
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 29 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582799278981648,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 9, 10, 11, 15, 20, 21, 22, 23, 16, 17, 18, 19, 24, 25, 26, 28, 27]⟩,
⟨3582799027384848,#[0, 1, 2, 6, 7, 8, 3, 4, 5, 12, 13, 14, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 25, 28, 27]⟩,
⟨3021967314924033,#[2, 1, 0, 11, 10, 9, 14, 13, 12, 5, 4, 3, 8, 7, 6, 15, 18, 17, 16, 19, 22, 21, 20, 23, 24, 27, 28, 25, 26]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 29 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 28) (decoded [7, 193, 770, 3073, 6146])) (decoded [1060, 1064, 1072, 1092, 1156, 1284, 1540, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← show decoded xs.toList=decoded [1060, 1064, 1072, 1092, 1156, 1284, 1540, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632] from decoded_of_quick (by decide +kernel),
      show insert (line 28) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact01P28
