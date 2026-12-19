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
namespace EFL13M33Three.TenCompact00P168
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 97, 168, 385, 1538, 6146]
def xs : Array Nat := #[524, 1036, 2060, 4108, 532, 1044, 2068, 4116, 2564, 4612, 3076, 5124, 536, 1048, 2072, 4120, 2568, 4616, 3080, 5128, 2576, 4624, 3088, 5136, 292, 196, 88, 280, 304, 208, 28, 324, 328, 336]
tenPlans 0x2a01480a200701a013008c0160188124a083042420a10a043022410a0880c2060830218a023012408a0480a2050828214806203081820c 0x300540090044021010408104042011004800b00140090044021010408104042011002602280120088042020810208084011800a0048022010808204082010c0850024011008404102040c00540240108082030814009004402100c004802200c00500240110060028012007 0x1a70465cb89409a5863c227396b15cc81346ba142a8362756bb0ca391a27839450 0xd8420dad22dbddaddd2d1d84dbd7d4ddd9 0x3a5096c1b82b0c7986245243c6857998137ab4185b736a026b7035491a4a539160 0xb82d2bdd521d76ddda4d8d7ddddadc82dd 0x3ac546b178910ca956248203c68b74691374ba184ba39b026c7035492aca539860 0xdadc24ddd2ddd7dbdd1dd4d78b14dddd9d 0x53690bc7a82b0c32861a9902c615744c1352b818ba7369486b7035491ac4239860 0xad5cdbdd621b7dabaddddd87da44dbddd2 0x1a3b06c458270ca38629420396814c98a17bc5184237647c6bb0c5753a913aa460 0x285dd5dd5ddb465ddb9d8bdbdddbbd82db 0x1a5704cb382b0ca36824560391457c94137ca81845b322865b70a6c2ba1c399760 0x5a61d5da2da8b7d2d2dd4d87ddddda92dd 0x203946c1a85b0c1a8634991326847c6c1572b8a8425379056b70c5491abac39860 0xd3dd4bbd3dd77adad1d4d77b4d4aaddd2 0x103976cab45b0c398647a9412685acac1472b8b872306a04653075bb1a1c399c62 0xdd8d451dd18dd6d522ad5dd73ddd8dddad 0x1a0756cb289b9c07863a2203c6854768157ac4182a4b5a746bb095413ac9351860 0xd9dd22dd22ddbdd5d3bddd44dddd972d1d 0x7ab04615382b0c538621424396817c9c137458185ba36a026b705c442aca399860 0xbddddbbdd25dd6dbbdcd1ddbbddada99d4 0x74a6c138b50059864ba213c285617a107c426942873ab379b1ba54901ac352946c 0xd50da0dcd8db8bb0bd8c1dd0dd83dd9d98 0x27b986401530a6735841b15b89432683426597203174a509a412a79786b35a6890 0xccbbccbbcbcc0cccccccccccb9cccccc2c 0x1ba92756304238b590a7606137594874b6285930214a580a9719264438783b1652 0xccacaccc6accccba8cccccb4cc8cccccc1 0x7406c19523aca4863b129301259a8b19726c5858b23a937ab20c54b8160713946c 0xc8a0addd4a4ddbddbddbdd8d05dd76dd8d 0xb379a61245821694573a124730a96458a9b0730589a620a1814365287673b5482 0xccbcccccbbc5cccccb1cc6bccccccccc5b 0xb847c193250ca5863402132605a17915726b084c6b3a8379b1b854908ac152946c 0xddadd0d836a46d8ddaddacd7dd3d76d9d9 0x297b65834ab4a2867139148739a658637a250302159640517129a54b8603b8472 0xcbcccccca9cccccbccccccccc5c70ccccc 0x1057469382a36054729b82a7961485b17843a92859613308961025ab34a6577cb0 0xcdcdccddccccccdd5dda1dcbcaccc4dd4d 0x1925467a3086b4975023a025831a74a836714930b978620617149a5298853b6452 0xccccccccabccccbccbc8ccbccbccc5bcbc 0x1306975482a8b72649a5324a59017685971364103259a40b3823b8c8166a754970 0xdbdcdc2ddbc0cccccaccccbccbccca2ccc 0x138425709a652a983760408169247a7596134b3025196a08b71b234458a6398572 0xbccccccbccccccbbcccccaccacccc1cccc 0x1045968372a839452a67b26a9453b771058a69283014a70b831243c79691465b80 0xdddcbcc2dcccccccccccccbcccca1c2cca 0x326975184a672193a45c19587b20484a6053930b47a52068715364298973816b2 0xccccc4ccbabacdcdcdcacccdbbcdbccdcc 0x1837904526a348b269a0505a71294662b7a59819203a48043736415b58173c8672 0xdca86bddca8dddbcccddd1bcccd7ddbcbc 0x7a062185b3c9a4863b0213b6054c821472c8595c923a8379b1b854906ca7639460 0x2dc1d02ada4ddbdcbddd1dddd5dd7c921d 0x248b56a139a39425861715693780b6289075a3021a74709a81b34648726359542 0xbacccccbab7ccccc7bcccccccbcccccbcb 0x18593a6724b63a975248004b9a1735641b98a718203752086736504498b53a1692 0xccbbccbbc7c2c22c2ccbccccccccccccca 0x1436982ab07b23596074a093718265a64975181042875204a831a56587693b3492 0xccbcccc1bba8ccccbccccccbccccccbcc1 0x59a6cb38147c04869b23137685402b1972685c20853ab37ab1415c901ac7239460 0xdda9adcdd89ddb0aaddbdd2d4d87d6ddd8 0x74a6c1382b0cb3869402a30185ba691426785c5782ba937602b95400cac1539468 0xdd4192cc3cddad2dd0ddadd255d1d79dd9 0x15a7492b8363507a8264921607498a38640b17285a49630159175249a336857ac0 0xcdcdccddbbbc0cdddbd2ddcbccbcccddd1 0x79b0c13825aca4869b02136a057b141972486c528937b376b2bc5490caa3529460 0xcdaaddac488d4d2cd0ddddd26a831ddd18 0x1608957432b5b9278a43623481079a459c38671062a75307862164aba3958c1b50 0xdcbdd626bd60daccddddddccdbddd62cc1 0x695701a8cb4ca0159b23836a85702b1402c86752b43a937682c964b018a5139410 0x2da594daddd7dbdd5ddbdd2cbddd7cbdd9 0x139578604ab509864327a27a41b98663784a15103284a509242ab3979515686370 0xcbc5ccc1cb0bccc5cccccccccbccbccccc 0x14359862a07370498526a02769b8158152964b3ab149620658103744377a38b592 0xcc7ccc7cccbbccacacccccccccccaabb1c 0x74a6c1b8295c95863b124321a5906b1046785c7c843a9346b59258b01cc31a7a60 0xddcc20d5da8ddb0029db9d4cd23dd59d7d 0x13604725ba99365a428700275b1a86194572b8389a7542061810396837943b6542 0xcccccacccccccccccccc1c8cabcc4ccccc 0x138a4962570ba85624937021846a5969731245307941520867153a4a98703bb682 0xccccccccaccccccccccc717c8cc0ccbccb 0x4b519362a8b346a529171a56783097409a85638201962098715734468b73c45a2 0xdcbbdd1bbbd2d22c286dddcbbc71ddcccc 0x128a9035467438596270a07a386915427916ac352019660b481a284457873935b2 0xccbcbccacbcc5dccddcccdbbbbcccdccca 0x5497c8a6230c7b863a02130625b18915028b642c843a9371b0b954a016c725946c 0xd5dd143d4dbada1dbddadcdddd3d7dd08d 0x7b56c1a8239ca4863b02130a8591721972486c52973ab370b2ba54968cc5139460 0x2dcc0dcc48d94bbdda2bdddcddd2ddd91d 0x12b769503a86a3982540705ba87934235197461048b962045836174a67213b85a2 0xcbcccacc79ccccc6ccccccccbccc1cccc8 0x1879b463a25a0753286b4263045b794159683b283015aa09671b796785214a4930 0xbcccccc2acccccccaccc5ccacccc1caccc
theorem inkColumns (i : Fin 34) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<34)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 34 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 6 matrix strips i=true := by
  change Fin 34 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3318971821732368,#[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 11, 10, 12, 13, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 30, 31, 32, 33]⟩,
⟨2987056749097488,#[2, 3, 0, 1, 6, 7, 4, 5, 8, 10, 9, 11, 14, 15, 12, 13, 16, 18, 17, 19, 20, 22, 21, 23, 25, 24, 27, 26, 29, 28, 30, 31, 32, 33]⟩,
⟨3581832911401488,#[1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 13, 12, 14, 15, 18, 19, 16, 17, 22, 23, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 6 6 matrix strips ops i := by
  change Fin 34 at i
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
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 6 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 168) (decoded [7, 97, 385, 1538, 6146])) (decoded [28, 88, 196, 208, 280, 292, 304, 324, 328, 336, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]) := by
  rw [← show decoded xs.toList=decoded [28, 88, 196, 208, 280, 292, 304, 324, 328, 336, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136] from decoded_of_quick (by decide +kernel),
      show insert (line 168) (decoded [7, 97, 385, 1538, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact00P168
