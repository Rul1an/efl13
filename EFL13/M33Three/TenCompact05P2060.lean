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
namespace EFL13M33Three.TenCompact05P2060
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 769, 1538, 2060, 3073, 6146]
def xs : Array Nat := #[4116, 4132, 4164, 4228, 2320, 2336, 2368, 2432, 4368, 4384, 4416, 4480, 2576, 2592, 2624, 2688, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 1284, 4356, 4612, 5124, 4360, 4616, 5128, 5376]
tenPlans 0xa805022411108a024812208504a40510284141094049024412105402901440a108c045022411104c025012409108424112049014 0x300540090044021010408104042011004800b00540090044021010408104061808a0048022010808204082020c0450024011008404102040c0050024011008404102040c0050024011008404102040c0050024011008404101800a004802201080600280120088028012007 0x3ab670c1582c41a976b241309859c850732b8537a538096462a4c74921aca73460 0x6ddddd677dd9bdb1a850d0cdd18594cd 0x147306c9a82b08a736c2c106a854c895162b0197a487b963123a9c452ba0b38460 0x3dad5d37ddd9dd75ad3556dd55d6dddb 0x7a134659c82b0c5486a2918c0654c9b3562a01b7673a09b61b30c54729a2c58891 0x3d1bd8874dd0ddbdd98ddd5d5d8180dd 0x147506c9382b0c79682a91307854c856b32b81063435a9681270c549b2aca03467 0xddb5ddd6d6cddd79d95ddbdd7addddca 0xb43801795a230c498a1291ac685bc85176271304ab35a96762c0354920abc70468 0xddd5dad50476cdd9495a8dd8d7dddd7c 0x197346c5a8240ca9863201367c59c8315621ba876058b9372b74c54917a0293460 0xaad8dd5dddd4dddad0d4db5dddcddcd 0x1a24065938c70ca38654239c0869c8b1736a3701571549820b14c54926aca23b60 0xba7ddd81bd5dd25dadd6bdd7dd8ddd78 0x6754ac180b2b0c5981a2013c6859c8b736823b57a420b9376a71054905ac293468 0x4d3ddd4da37dad15ddd7dd1dddd19cdd 0x5a73b9081c280c74b63261347b59c18a5627518ba83509646ba2c52971ac493460 0x6d7da6dda94dbdddd4b0dd0dd4cdddc4 0x197346c0b82c06a4853a41376859c8b1542b0a17853809b7297ac14916ac23b460 0xdb5d5dd5ddd0d6d7d0ddddca6dd5d6cd 0x647052b9a8cb0ca9853971306854c85ab66a321b842809376b7c15497cac173460 0xdad1ddd513ddd21dd0105030d9d5d2d1 0x46932b5a172571963b13765809024973ac1462858ab45693057ab17028924a813 0xdacacc8ddcb8dcbcdccccdbdcddddcdc 0x107346c9a82c08a7463291364854c85a9621b70c5035b968ab54c907291c183460 0xdada57dadddd7d5ddd5dd6bdad86dd8d 0x39b7465ca82b0ca98612014c3854c195372b615a883069b72a73c54b01a9278406 0xaaddbda16ddd6dbad86dd71d9dddd0c 0x1a7346c9b8289ca4073291360754c85ba62b81076736590b2c109549ab182a346c 0xabd05dd54ac0dd5ddd0dddd5add580dd 0x1a7346cb582b0ca98532913068c4cb39a6285a076560b983a210c7492b1c138465 0x9550a8d74d0d7d79ddd5dddbdddd90db 0x1478b6c9532a0c59876b913528c1c8953a24b607a738a9640a1bc514276c0439b8 0xdd75da3706ddd6dd0ddddddd5dbdddd0 0x9a7146b5c83b06a48c12413c97598561bac05b87a73056b2289bc17041aa234460 0xddcd8dddd6dd4dddd4dcd0dddd56ddd2 0x1734b6c05a265c4983b2013a9c59c80b742b5167aa6509377412c5291b4867c4a0 0x8ddd8a88bdd9d63ddd0a8ddddd839dca 0x147c5609a82b05a968c2013c785948ba5124713ba73cb968521ac04928a06b3467 0xda734d80d3d9d6bd4d6dd6ddd478dd0d 0x3a7b46c0982b0c648955473068c9c8ba342a51036035a9b82b17c54761ac273460 0xd9dbad8d1ddd16dd6ddadd51daddddd8 0x1a75b0c2689b0ca5897291306854c915b6627a13873849526ba4c8492ba0173350 0xdddda83dd3cdddddad8db05d6ddcb4dd 0x1a730589bc2b05a4c73271906859c8b35a2b4a08673569b46012c32915ac481470 0x3addc7c7dad6dd7dd8dddd4dddcdddd4 0x3a78b690c1470ca9524241309859c84a13602137543809721b72c57b68a5c63960 0xacdd5d8dbaddb6ddd85dbd2d6dc1d2dd 0x1a6345c9b82b0ca9352241306859c8ba7320815b675b09386214ac4917ac783460 0xad73dddddd0945ddd8d5d0ddad8dddc7 0x5a4b061738cb0ca97642460c9859cb615a2805176458b93132a1c54928acba3760 0xa333d8d7dd19ddd7dd702dbda8dd962d 0x1a7046c9b82bac7980324130795960b15c2b5387683509bc4271c56127acba8460 0xad5d88d4a6cd4ddd6a84dd53dd5d46dd 0x4a9b7216381c75a6b935897ab609b182563b2418243a01705184698a530764752 0x5c6cc5cccc2cd7dddc68ccccdad2bccc 0x43b80ac9672bac59871241c76859c805342051ab6438b9a76b73514921aca30048 0x3d6d577d0ad9ddb5dd07dd51d0d70dcd 0x1576a2b43831a92b6729a670bc0b387964b1352853108720819479a4652a54361 0x944ccddcddddcacccccd6ccc4cc6d9db 0x61754ac3b92b03978ca26c30a854a856c1b92107a03256876b12c549b1a7859460 0xd8b099d74d0dd8739d50ddcddd8cddc8 0x1a4896c5732b0ca4862241069859c351ba2ab0315b3804672719c549071ab3c468 0xd7773dddd0cdd6ddd356d8b0ddd6d60b 0x1a745c9b362b0c9486a2013c4959c8ba542ba5876730b8a462109570251c18346c 0xd3866d7daddd8ddddd6dd4dddd5809b 0x147305b9a8280ba47532913c60549a81b62c1087673854bc62108b4925acba3469 0xda7ad6d7ddc6d5d79d05dcddadd5dddd 0x3a78b6c952145ca906b20137b85968b1a32b5a316735098c2014ca49618c873460 0xdddadddd6c94dcdd8014dddddddd4c2 0x3a9b47c5082b0c79812296310c5458bc73025a376c32a9816b14a54907a869346c 0xdddd8187471dddddd0d1bddddd8addd6 0x1a7046c5382b0ca48659213706445823b6b951873238096c0a7bc5491bac279410 0xadbd8dddddc57dcdad2db6dda9d69bcd 0x5a7b46c908240ca986b20137b859c86a13215736ab3059670274c54921bc138460 0xdd1dd38616c94ddddddd41ddd1878dc1 0x597341c0b62b0ca4761a4130c859c8b2342a81576b580937697c254921aab73468 0xd8db66d7ddddd8ddd8d6da80dd8d6dd0 0x3ab670c1582c41a976b241309859c850732b8537a538096462a4c74921aca73460 0x4dddddd77dddbdb1a850d0cd2d85d4c1 0x9a734c50b82b0ca48655913c7844c8b136820517ab3209676970154927aca8346c 0xdadbdd3ddaddddd1ddddddddddd6dddd 0x1a7806b9542b0c59872241396859c835b62b503764689a372170c540c7acba3468 0xdad3dddddaddcddddd3dddddddddddd9 0x197346c0b82c06a4853a41376859c8b1542b0a17853809b7297ac14916ac23b460 0xddddddddddddddd7ddbdddcdddd5dddd 0x647052b9a8cb0ca9853971306854c85ab66a321b842809376b7c15497cac173460 0xdadddddddddddddddddd5dddddd2ddd1 0xbca6417598280c69573241396753c8b95625018a7038b9a72ba7c441c8a023c460 0xdcd9dddad3dd4ddaddddd60dddd1d1dd 0x1478b6c9532a0c59876b913528c1c8953a24b607a738a9640a1bc514276c0439b8 0xddd5ddddddddddddd2ddddddddbdddd0 0x3a7106c9b82b0c69852241376859c8ba53250b376438ab57207ac14169ac173460 0xddddddddddcdddddddddd5dddd8dddd9 0x3a74b6c9082b0ca9765201395849c561b33852a7620896571b7ca4432b8ca73460 0xddd1ddddd6dddddd4dddddddddd2ddd9 0x147c5609a82b05a968c2013c785948ba5124713ba73cb968521ac04928a06b3467 0xdadddd8dddddddbdddddddddddd5dddd 0x59436170a8240ca9862a21cb7059b825760b5a1784385927623a7549c1ac193b60 0xddddddddddddcddddd0dddddddd6dddb 0x3476a90cb82b0c5489a2013c6859c8b4532b5137a73809b46a12c52941a7b53460 0xddddddddd9dddd7dddddddddddd1dddc 0x5a7b46c908240ca986b20137b859c86a13215736ab3059670274c54921bc138460 0xddd3ddddddd94dddddddddddddd7ddd1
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 6 matrix strips i=true := by
  change Fin 32 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863420437008,#[0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 6 5 matrix strips ops i := by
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 6 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 2060) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1284, 2320, 2336, 2368, 2432, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [1284, 2320, 2336, 2368, 2432, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 2060) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P2060
