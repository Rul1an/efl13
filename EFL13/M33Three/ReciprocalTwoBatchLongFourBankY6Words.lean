module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY6Base
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY6WordBatch0
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY6WordBatch3
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0210
def lp4y6p6N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y6p6N bits n (z >>> bits)

def lp4y6p6P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y6p6P a b n (z >>> (a+b))

def lp4y6p6C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y6p6C n (z >>> 8)


end EflAux0210
open EflAux0210 (lp4y6p6N lp4y6p6P lp4y6p6C)
def e176 : Rep := lp4y6p6N 9 24 0x8140580a048220c0502210882281208842180a048220c050240c05
def d176 : Masks.Data := ⟨lp4y6p6C 18 0x683828186747272616554463134281718070,24,9,0x44c40123020102c80049060060190201a20209a000544100825401248802082600a109009206020528021122006414006409010a50,lp4y6p6P 32 32 8 0x3ffbb0003ff770003fef70003fdfb0003c7eb0003cbd700037f5f0003bfaf0001f7fe0002fbfd0002fbff0001f7ff0002bdff00017eff0002beff00017dff,lp4y6p6N 32 11 0x3c33c0003333c00030c0c0000f0c00000cc3000003ccc00003c03000030fc000003f000000303000000ff⟩
def v176 : Doubles.Fields := lp4y6p6P 9 21 24 0x1f79c0805ed9011e07fb0058dfea01c2afa4078f2a881f4379807f2f4501fcf29105f3e6420ecde1047fd34280ef57890779a6221b97e0846e63e1817fb78503be66121ff3e0447fd1e0c1f7818285ff38091b9f181877b9805
theorem proof176 : Sound w176 := Quick.quick_sound (D := d176) (V := v176) (E := e176) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e180 : Rep := lp4y6p6N 9 23 0x40a02c05024110602811084411408842180a048220c050240c05
def d180 : Masks.Data := ⟨lp4y6p6C 20 0x8878681877473766566525247323623281518060,24,10,0x18224044809082980014450040c480040a6042502008215012206084c10042228084890020a880105140445020128a0005086018019042d00088015,lp4y6p6P 32 32 9 0xffff7000ffffb000ff5ff000ffaff000fe2ef000fd1df000d7fdb000ebfe7000d7dff000ebeff000efffe000dfffd0007fffb000bfff7000bde7f0007edbf000b9ebf00076d7f,lp4y6p6N 32 12 0xf03c3000cc0cc000cc030000c3c03000c030c0003c03f00033c3300030ccc000303300000f303000030c30000300c⟩
def v180 : Doubles.Fields := lp4y6p6P 9 21 24 0x5ff9c081f979017825fb00e33eaa070f7fa41a163c88770ff981f4dfe503f3e2911f8fc6425b3be105fe276287fce78916f2e6227dcfe084ffc6a185bf27851bd5a4127fb7c045f7e1e0c77f99829fbe58097fe41819dff9805
theorem proof180 : Sound w180 := Quick.quick_sound (D := d180) (V := v180) (E := e180) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e181 : Rep := lp4y6p6N 9 23 0x40a02c05024110602811084411409044210c048220c050240c05
def d181 : Masks.Data := ⟨lp4y6p6C 20 0x7848382857271766567574248313825281717060,24,7,0x1904202480502059000482502488104321008480904950000482500904a084848042501029060042510,lp4y6p6P 32 32 9 0x3ff700003ffb00003d7f00003ebf00003ebf00003d7f000035ef00003adf00003bff000037ff00001fbb00002f7700001eff00002dff00002fdb00001fe700002eff00001dff,lp4y6p6N 32 7 0x3c30000033cc0000333000000fc000000c0c000000fc00000003⟩
def v181 : Doubles.Fields := lp4y6p6P 9 21 24 0x3bf1c081fea901583ffb01e36aea068e7fa40e3272887517f981fc8ae503f0e4911f8f66426f3fe105ee65e286fde7891fd7e4225fdfe085fd87c187fe678517f9e6127ba760457fe1e0c6ff99829d7c780975f61819fbf1805
theorem proof181 : Sound w181 := Quick.quick_sound (D := d181) (V := v181) (E := e181) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e182 : Rep := lp4y6p6N 9 24 0x8140580a048220c0502210882281208842180a048220c050240c05
def d182 : Masks.Data := ⟨lp4y6p6C 18 0x885828188757374655458444836271618040,24,10,0x1084600a41800620500943000502501090a004e0200906400a209005484010c84009070012058005406012058004a21012118008a60004e02009091,lp4y6p6P 32 32 11 0xfffdf000fffef000ff77f000ffbbf000fddf7000feefb000fef7e000fdfbd000f9fff000f6fff000dfdff000efeff000e7bfb000db7f70005ffff000affff000bfffd0007fffe000bd6af0007e95f000b7eff0007bdff,lp4y6p6N 32 14 0xcc3c0000c0cc3000c030c000c003c0003cc0300033c030003330300030f3c00030cc00000fc000000f3030000c0f00000c03c0000003f⟩
def v182 : Doubles.Fields := lp4y6p6P 9 21 24 0x1bf9c0807fe9011a1ffb00789d6a01c39fa4078fae881fc7b9807e67e500eda6910777e642174fe104779be281fa778903b8a2221be7e0846fe3e181ff938505da66121ff940445db9e0c1fd490287efb8091bff181877fd805
theorem proof182 : Sound w182 := Quick.quick_sound (D := d182) (V := v182) (E := e182) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e183 : Rep := lp4y6p6N 9 23 0x40a02c05024110602811084411408842180a048220c050240c05
def d183 : Masks.Data := ⟨lp4y6p6C 20 0x7858281887674756164525248373825281117040,24,8,0x15108040a4108029104810600221a004065024085080d2002140604486001452000308601300a080a90088111040a60,lp4y6p6P 32 32 10 0xffdb0000ffe70000ffef0000ffdf0000ff5f0000ffaf0000fd750000feba0000febb0000fd770000dffe0000effd0000e7ff0000dbff00006eff00009dff00006bbf0000977f00009fff00006fff,lp4y6p6N 32 13 0xf00c0000ccf00000ccc30000c3030000c00f00003f0300003c300000333c0000300f00000f3c00000ccc000003f0000000fc⟩
def v183 : Doubles.Fields := lp4y6p6P 9 21 24 0x6df940817ff9016827fb01c23f6a038f5ea4161e5e887f0ff981f85fc503f3c6911f4fe6427b3aa105f727e287fce7890ff362225f4f6085dec76187df678517ddc6127ff7e045fb61c0c7ff99829bf878096fe61819def9005
theorem proof183 : Sound w183 := Quick.quick_sound (D := d183) (V := v183) (E := e183) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e184 : Rep := lp4y6p6N 9 24 0x8140580a048220c0502210882281208842180a048220c050240c05
def d184 : Masks.Data := ⟨lp4y6p6C 18 0x784838187747275635258474737281316040,24,9,0x914800429202018600522801051800504600462801019400121a008c21009412006105010e20021086021184004829010a0a004590,lp4y6p6P 32 32 9 0x3ffef0003ffdf0003fdbf0003fe7f0003e6ff0003d9ff0003ebff0003d7ff00037ff70003bffb00037b7f0003b7bf00039fde00036fed0001be7f00027dbf0002dfdb0001efe7,lp4y6p6N 32 11 0x3fcc00003c00c000330c3000303030000c03c000033c0000030cc00000c0c00000c0300000330000000f0⟩
def v184 : Doubles.Fields := lp4y6p6P 9 21 24 0x1ff8c08077f9011c1ffb00781fea01a29da4078fba881fc7e9805d67c501bcf59103b706421fdba1047f8ae2817677090779e6220ee4608477e3e181ff968507f666121fb1e0447f79e0c177e90286fbb0091fb7181877fd805
theorem proof184 : Sound w184 := Quick.quick_sound (D := d184) (V := v184) (E := e184) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e187 : Rep := lp4y6p6N 9 24 0x8140580a048220c0502210882281208842180a048220c050240c05
def d187 : Masks.Data := ⟨lp4y6p6C 18 0x684838286747375665158434636281117040,24,11,0x506401058200089600552000482500054a00091a0080a5009026000c19004069009190010a82006405009490006045010894004149020c0500416801210a0094a0,lp4y6p6P 32 32 13 0x3ff7af003ffb5f003fdfbf003fef7f003fddfb003feef7003feffe003fdffd003dbfd7003e7feb003b7a7f0037b5bf003bbfff00377fff001ffdfb002ffef7001ddfff002eefff0017ffff002bffff002e6bff001d97ff0026ffff0019ffff002bf76f0017fb9f,lp4y6p6N 32 12 0x3f033c003c03c0003c00030033030f0003c33c0003300c0000f0030000cc30000033c000000cfc00000c03000003f0⟩
def v187 : Doubles.Fields := lp4y6p6P 9 21 24 0x1ff8c08077f9011e1feb00781fea01e31da4070fbe881747f1807767e501b9d79103b386421fdba1047f8ae281fe768906e966221de7e0847fe3a18177970507f666120ee860447f79e0c177e90286ef38091dff18187fdd005
theorem proof187 : Sound w187 := Quick.quick_sound (D := d187) (V := v187) (E := e187) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e188 : Rep := lp4y6p6N 9 24 0x8140580a048220c0502210882281208842180a048220c050240c05
def d188 : Masks.Data := ⟨lp4y6p6C 18 0x684828186737273626458473633251317040,24,8,0x204c100621200601a0209c00209c00052210091a000221a01028602084900842a02134000620502089200493000a448,lp4y6p6P 32 32 9 0xfffe0000fffd0000f7db0000fbe70000daff0000e5ff0000ef6f0000df9f00007dff0000beff00006fff00009fff0000bff700007ffb0000bfbf00007f7f0000b7ef00007bdf,lp4y6p6N 32 10 0xcc0c0000c3300000c0cc0000300300000cf000000c03000003f00000030c0000030300000033⟩
def v188 : Doubles.Fields := lp4y6p6P 9 21 24 0x1fb9c0807fe9011607f30078deea01c3bfa4078e3e881fc5e9807f2ee500ece7910773e6421fcbe10477d3e281ff378903bda6221ba7e0846ea3e1817f370507fe62120efae0447ff0e0c17f490287d710091baf181877fd805
theorem proof188 : Sound w188 := Quick.quick_sound (D := d188) (V := v188) (E := e188) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch6 : Certified part6 := by
  intro i hi
  simp only [part6,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proof176
  · exact proof180
  · exact proof181
  · exact proof182
  · exact proof183
  · exact proof184
  · exact proof187
  · exact proof188
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0210
def lp4y6p7N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y6p7N bits n (z >>> bits)

def lp4y6p7P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y6p7P a b n (z >>> (a+b))

def lp4y6p7C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y6p7C n (z >>> 8)


end EflAux0210
open EflAux0210 (lp4y6p7N lp4y6p7P lp4y6p7C)
def e189 : Rep := lp4y6p7N 9 22 0x20501602812088301408842208a048210c0502411060280c05
def d189 : Masks.Data := ⟨lp4y6p7C 19 0x88685838674727768555148373827241116050,24,7,0x44a0801212200c418020065011510022061022411000b88021a2001018a02036000188601208600c409,lp4y6p7P 32 32 9 0x3fef00003fdf00003f5f00003faf00003fbf00003f7f00003dfe00003efd00003eff00003dff00001ffb00002ff7000017ff00002bff00002ff700001ffb000023ff000013ff,lp4y6p7N 32 10 0x3f00000033f00000303c0000300300000fc000000ccc00000c3c00000c030000030c000000c3⟩
def v189 : Doubles.Fields := lp4y6p7P 9 21 24 0x3bd1c080dff901383ffb00f11f6a03c357a40d1a7c883f0ff9807e4be5037ae7110b6fe2423ebfa104b727a283bce7890ff3e6223f8d6084fdc7e182df66850df9e4123bf7e044fbe0e0c3bf99828ffe78093f7e1818ffd9005
theorem proof189 : Sound w189 := Quick.quick_sound (D := d189) (V := v189) (E := e189) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch7 : Certified part7 := by
  intro i hi
  simp only [part7,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl
  · exact proof189
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join batch0 batch1) (join batch2 batch3)) (join (join batch4 batch5) (join batch6 batch7)))

theorem atBit {k : ℕ} (hk : usable k = true) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P :=
  access allSound hk

theorem atKey {k : ℕ} (hk : k ∈ keys) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P :=
  atBit (List.all_eq_true.mp hits _ hk)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY6.Words
