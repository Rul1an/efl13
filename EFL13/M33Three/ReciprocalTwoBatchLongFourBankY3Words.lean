module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY3Base
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY3WordBatch3
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY3WordBatch9
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0194
def lp4y3p12N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y3p12N bits n (z >>> bits)

def lp4y3p12P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y3p12P a b n (z >>> (a+b))

def lp4y3p12C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y3p12C n (z >>> 8)


end EflAux0194
open EflAux0194 (lp4y3p12N lp4y3p12P lp4y3p12C)
def e356 : Rep := lp4y3p12N 9 24 0x8441205016028110842810882301409044210c0502411050240c05
def d356 : Masks.Data := ⟨lp4y3p12C 18 0x382818776737662616755524137261318040,24,9,0x91480120340014290120920089420004b10012490240a200149800484501192000c4060108b002234000121901082600a4060240c8,lp4y3p12P 32 32 14 0x3ffaf0003ff5f0003f7ef0003fbdf0003f9df0003f6ef0003cd7b0003ceb700037eff0003bdff00036ff600039ff900034fff00038fff0003b7f700037bfb0003b9fb000376f70001feff0002fdff0001bfbf00027f7f0002f79f0001fb6f0002fbff0001f7ff0000ff7d0000ffbe,lp4y3p12N 32 14 0x3f03c0003cc0300030c3c00030330000300f3000300cc0000fc300000cf3c0000c0cc00003fcc000030f00000303300000cc300000303⟩
def v356 : Doubles.Fields := lp4y3p12P 9 21 24 0x3fafc200ffdd0401f71c080afe9011c0ff300618bea0145cfa2071ede840f0dd9407e2e6421d8761047fc7c301eb2b8a03dcd6241ff388885f478211df478607af4e141bec98487fe78111ffe90283dfb00917dd18186fb9805
theorem proof356 : Sound w356 := Quick.quick_sound (D := d356) (V := v356) (E := e356) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e361 : Rep := lp4y3p12N 9 22 0x211048140580a044210a042208c05024110843014090441405
def d361 : Masks.Data := ⟨lp4y3p12C 19 0x58281877378646163525748363625251117020,24,8,0x4488100a054042105019028040a4202152002480a04a42004620201150101220a0410850080a90122500050a4020c50,lp4y3p12P 32 32 9 0xffdb0000ffe70000ff5f0000ffaf0000fdf70000fefb0000f5ff0000faff0000fbaf0000f75f0000dffe0000effd00004eef00008ddf0000bebf00007d7f00003ffb00003ff7,lp4y3p12N 32 11 0xf3030000f03c0000c30c0000c0f000003fc000003c3c000033f0000030fc00000fcc00000c030000000f⟩
def v361 : Doubles.Fields := lp4y3p12P 9 21 24 0x3f1ec201be9f0405df9c081dff901282ff300c63f6a019f93a20e5f9e841e373940e8de2423e3ce104fb0fe303f49f8a0ef19a243fcc98887f3c82137b1d860bf99c143f779848f75f8112fe99028ffe78093ffe1818def9005
theorem proof361 : Sound w361 := Quick.quick_sound (D := d361) (V := v361) (E := e361) (m0 := 5) (n0 := 10) lab tri (by decide +kernel)

def e365 : Rep := lp4y3p12N 9 24 0x8441205016028110842810882301409044210c0502411050240c05
def d365 : Masks.Data := ⟨lp4y3p12C 18 0x682887571756461635248323825271117040,24,8,0x23081004928008452002381014281028910023022000658000b90004468004461018814014488022a02009046022109,lp4y3p12P 32 32 11 0xfff70000fffb0000ffdb0000ffe70000f9bf0000f67f0000dbff0000e7ff0000efee0000dfdd0000eeef0000dddf00007d5f0000beaf000077bf0000bb7f00006e7f00009dbf0000bffb00007ff70000baff000075ff,lp4y3p12N 32 12 0xcc0c0000cc030000c0330000c00f00003c3000003c0f00003303000030f000000cf0000003cc0000033c00000333⟩
def v365 : Doubles.Fields := lp4y3p12P 9 21 24 0x6d9dc201fb9f04057f1c080feb901180ffb004397ea008f9fa2063f8a841b12f9403c7e6421715e1047b1f6301d6978a07eb9c241bea98883fbf8211ff1a8603fd9e141fe7984875dd8111fb990287fa780917f418187b79005
theorem proof365 : Sound w365 := Quick.quick_sound (D := d365) (V := v365) (E := e365) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e368 : Rep := lp4y3p12N 9 22 0x2090280b0140884214082301409044210c0502411050240c05
def d368 : Masks.Data := ⟨lp4y3p12C 16 0x78581857376626162514732382413120,24,10,0x945000482c000c5400222a00818c00126200880d0044520091180044c2008984001268002a2800444300222a009105003414004a48009103004ca0,lp4y3p12P 32 32 8 0xffff7000ffffb000f577f000fabbf000efedb000dfde7000c5feb000cafd70007f9bf000bf67f0005afef000a5fdf000b7dff0007beff000adfff0005efff,lp4y3p12N 32 7 0xc030c000330c0000300cc0000cc300000c33000003c0c00000003⟩
def v368 : Doubles.Fields := lp4y3p12P 9 21 24 0xfe7c2003fe70400ff8c08037fd010707db0018c7ea0073e3a201c7ee8403c4f9401f1f24207c7b1041fe6e3007fa58a00feae2407dbc88815efc2107dc78601ef6a14057dc8481ff741106f448281ef980907eb00181bd6c05
theorem proof368 : Sound w368 := Quick.quick_sound (D := d368) (V := v368) (E := e368) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e372 : Rep := lp4y3p12N 9 24 0x8441205016028110842810882301409044210c0502411050240c05
def d372 : Masks.Data := ⟨lp4y3p12C 18 0x483818774737664636856524838261518070,24,9,0x144a000a1410242a00128050090a401285001486000141900a3080010a502485000a20900141500a2820082580121050219400144a0,lp4y3p12P 32 32 10 0x3f6eb0003f9d70003fbff0003f7ff0003d7bf0003eb7f0003edff0003deff0003eeff0003ddff00037fef0003bfdf00037f770003bfbb00037f5f0003bfaf0001fffe0002fffd0001ffd70002ffeb,lp4y3p12N 32 12 0x3c3030003c0cc0003033c0000fcf00000f3cc0000c3300000333c0000300300000ccc00000c03000003f0000000fc⟩
def v372 : Doubles.Fields := lp4y3p12P 9 21 24 0x3fcfc200ffd70401ff94080eee9011c0fdb0071c7ea0187efa2070ece841b8df9407e182421f8de10477c7c301ff2d8a05d8de241bf398883b4f8211fb8b8603b75e14176d98487ff70110ede98285dbb8091ffd18186ffd805
theorem proof372 : Sound w372 := Quick.quick_sound (D := d372) (V := v372) (E := e372) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e373 : Rep := lp4y3p12N 9 24 0x8441205016028110842810882301409044210c0502411050240c05
def d373 : Masks.Data := ⟨lp4y3p12C 18 0x682818574727863626753584133231118060,24,8,0x1083102208600205501092800910a0002710129080202860140e000a809012814024282024908012406009441020330,lp4y3p12P 32 32 9 0xff660000ff990000f7bf0000fb7f0000f9df0000f6ef0000efef0000dfdf00007fdb0000bfe700007f770000bfbb000058fb0000a4f700009fbf00006f7f0000a7ff00005bff,lp4y3p12N 32 8 0xf0cc0000c0f00000c03300003cc0000030c300000c03000003cc0000033c⟩
def v373 : Doubles.Fields := lp4y3p12P 9 21 24 0x3bcec2007fdf0403f79c080bff901180edb0031cfca01c76fa2070f5a841e8df940763e6421f87e1046fc36301df2f8a07bcde241fb188885d8f821176cf8607fd5e140ffd904877f78111efe98287f68809176f18186ff9005
theorem proof373 : Sound w373 := Quick.quick_sound (D := d373) (V := v373) (E := e373) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e374 : Rep := lp4y3p12N 9 22 0x211048140580a0421408441180a04822108602812088281206
def d374 : Masks.Data := ⟨lp4y3p12C 19 0x58483837271786462655258453435232716050,24,11,0x121210282820084c402501201203202104c0409880210160040a90121140291400106a002104a0126040481220226080148c004210c0048c8041026020682013104,lp4y3p12P 32 32 13 0x3fdddd003feeee003f7ff7003fbffb003faffb003f5ff7003df2e7003ef1db0036ef7b0039dfb700367eff0039bdff0039ffff0036ffff0033f96b0033f697001fffbf002fff7f001feffe002fdffd001fb7ff002f7bff002fefbf001fdf7f002effff001dffff,lp4y3p12N 32 11 0x3c0c030030f0c3003030f000300cc0000f030c000ccc0c000cc333000cc0cc000303c000003c300000303c⟩
def v374 : Doubles.Fields := lp4y3p12P 9 21 24 0x778fc201ffcb0405d7dc081bff901180d7300e39faa038fcfa20a2f8e843e1bf940fc7f242331fa104cf8ee303ee4f8a0fd8ce242fa6d888ff9f0213ff8e860f74ce141fe95048beeb81133fc9828f7538093eff1818fffc805
theorem proof374 : Sound w374 := Quick.quick_sound (D := d374) (V := v374) (E := e374) (m0 := 6) (n0 := 9) lab tri (by decide +kernel)

def e375 : Rep := lp4y3p12N 9 23 0x422090280b0140882810882301409044210c0502411050240c05
def d375 : Masks.Data := ⟨lp4y3p12C 17 0x6858387757178676268525342342327120,24,11,0xa1a001121800892201029400890601042900144a000a85010a9000a02900880700123800498200a430004298001407008285010c60006188011205011442008838,lp4y3p12P 32 32 14 0x3fd7ff003febff003f7fef003fbfdf003f7bff003fb7ff003fbffe003f7ffd003dfff7003efffb003ddfff003eefff003ebb7f003d77bf0035ffab003aff57003bffdf0037ffef003afe7f0035fdbf003afaff0035f5ff001fb7fb002f7bf70017edbf002bde7f002f7edb001fbde7,lp4y3p12N 32 12 0x3c3c0c003c0303003033030030303c003000cc000c03300003c03c00030c03000303030000fcf30000cfc00000c0cc⟩
def v375 : Doubles.Fields := lp4y3p12P 9 21 24 0xef6c20076e70401bfec0807fed010e07bb0030e36a0063f7a2038fe6840f86f940371b24207c7f1043fe2e300fb978a01fe66240b79e8883ba78210fda78603bba21407fee8482dfbc110fff282837f94090ff500183efe405
theorem proof375 : Sound w375 := Quick.quick_sound (D := d375) (V := v375) (E := e375) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch12 : Certified part12 := by
  intro i hi
  simp only [part12,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proof356
  · exact proof361
  · exact proof365
  · exact proof368
  · exact proof372
  · exact proof373
  · exact proof374
  · exact proof375
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0194
def lp4y3p13N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y3p13N bits n (z >>> bits)

def lp4y3p13P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y3p13P a b n (z >>> (a+b))

def lp4y3p13C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y3p13C n (z >>> 8)


end EflAux0194
open EflAux0194 (lp4y3p13N lp4y3p13P lp4y3p13C)
def e376 : Rep := lp4y3p13N 9 24 0x8441205016028110842810882301409044210c0502411050240c05
def d376 : Masks.Data := ⟨lp4y3p13C 18 0x784818874737663616552534235251118040,24,9,0x1180a00c1410140d000182a00c06801088601448402024a00a0d002422100a0320212090212090148c0008489010906011824022242,lp4y3p13P 32 32 12 0x3fffe0003fffd0003ffdd0003ffee0003f76f0003fb9f0003fbfb0003f7f70003efbf0003df7f00035dfb0003aef70003beff00037dff0001f7ff0002fbff0001faff0002f5ff0001bfdf00027fef0002c3f70001c3fb00027f6f0001bf9f,lp4y3p13N 32 10 0x3f00c00030c3c000300c30000fc030000cc3300003f0c000003c00000033000000303000000cc⟩
def v376 : Doubles.Fields := lp4y3p13P 9 21 24 0x3f63c200d75f0401ff8c080eff9011c073b00618f6a00c7efa2070fde84168df1403e3e6421f8ae10477c7a301fb2f8a05bcdc241f5198883fcf8211becd8603ff5e141fbd98487fd481116fe90287d738091ffa18186fbd005
theorem proof376 : Sound w376 := Quick.quick_sound (D := d376) (V := v376) (E := e376) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch13 : Certified part13 := by
  intro i hi
  simp only [part13,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl
  · exact proof376
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join batch0 (join batch1 batch2)) (join (join batch3 batch4) (join batch5 batch6))) (join (join batch7 (join batch8 batch9)) (join (join batch10 batch11) (join batch12 batch13))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY3.Words
