module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY4Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0197
def lp4y4p0N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y4p0N bits n (z >>> bits)

def lp4y4p0P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y4p0P a b n (z >>> (a+b))

def lp4y4p0C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y4p0C n (z >>> 8)


end EflAux0197
open EflAux0197 (lp4y4p0N lp4y4p0P lp4y4p0C)
def e4 : Rep := lp4y4p0N 9 22 0x2110280b01088222108823012088421409044180a048180a03
def d4 : Masks.Data := ⟨lp4y4p0C 19 0x68583877674766261675158434148373238280,24,7,0x1480a042680042441019006003025020988014188003224048025012980018980021250004a30022046,lp4y4p0P 32 32 5 0x3daf00003e5f00003eff00003dff00003bff000037ff00001f5f00002faf000027ff00001bff,lp4y4p0N 32 7 0x33f00000303300000f3000000cc000000c03000003030000000c⟩
def v4 : Doubles.Fields := lp4y4p0P 9 21 24 0x7d61c201fffb0406fffc080fbed01281ffb00e35ba8438fb6208e3ffc813e1fe910ec3ee42371df104fb83e302fe7e890fe9f6221d67f084efa2a141d78f848bfe3c111d7f0830bffc60a3eff1024dff7a063fbfc014ff5bc03
theorem proof4 : Sound w4 := Quick.quick_sound (D := d4) (V := v4) (E := e4) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e5 : Rep := lp4y4p0N 9 23 0x422090280b0108824091084411809044210a048180a048180a03
def d5 : Masks.Data := ⟨lp4y4p0C 17 0x5818775727562635251564342483332360,24,9,0x98280144c00110a800c94000ca100024890008a301421801424200a1090104c400182900ca100110a80088150112480040a300a144,lp4y4p0P 32 32 6 0x3fffb0003fff70003f6ff0003f9ff0003dd7f0003eebf0003d9ff0003e6ff0003b7d700037beb0002ef6f0001df9f,lp4y4p0N 32 6 0x3c03000003c3000000cc00000030c000000cc00000003⟩
def v5 : Doubles.Fields := lp4y4p0P 9 21 24 0x1ff8c200ffef0403576c080fbb5010c0edb0021efe840c7df20831fec810f9ff9103e7ee420d9ff1043f80e300de3f8903f8fe2206a3f0841af1e140dfc78483ff1c110ffd80301afe20a0fff80243fbb6060f5760142fefc03
theorem proof5 : Sound w5 := Quick.quick_sound (D := d5) (V := v5) (E := e5) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e6 : Rep := lp4y4p0N 9 22 0x2110481405808441110844118090442109044180a048180a03
def d6 : Masks.Data := ⟨lp4y4p0C 19 0x48381857471756362685651554441423137280,24,8,0x525000a4a042a4002842200484604801900501a028481042940028424042841024118005118048604018809020644,lp4y4p0P 32 32 7 0xffef0000ffdf0000ffbb0000ff770000fdff0000feff0000faff0000f5ff0000dfff0000efff00007fff0000bfff0000b7ff00007bff,lp4y4p0N 32 9 0xcc0c0000c3030000c03000003f0300003330000030c000000c300000030c000000ff⟩
def v6 : Doubles.Fields := lp4y4p0P 9 21 24 0x7ff8c200df7b0407eff4081fdfd013817fb00e3bf88438ffea08e3ffc81361b4910747be423f1fe104ff81a301de2e890ff0ee223b61f084fff1a143ff47848bef1c113ff78830edf660a1dfe9024beffa063fdfa014dbed403
theorem proof6 : Sound w6 := Quick.quick_sound (D := d6) (V := v6) (E := e6) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e7 : Rep := lp4y4p0N 9 22 0x21104814058084412048842208c04822108502411060280a03
def d7 : Masks.Data := ⟨lp4y4p0C 19 0x78483867471776368565342414736343727180,24,10,0x28c0401008b04880901149002812101240a004c14023101022112010249022302048c800288a0013009012281028460028520040849042a08014450,lp4y4p0P 32 32 9 0xffdbf000ffe7f000ff7ef000ffbdf000ffaff000ff5ff000dfcdb000efce7000e9f7f000d6fbf00077bff000bb7ff000797f7000b6bfb0005ffbf000aff7f000befff0007dfff,lp4y4p0N 32 10 0xff3c0000f000c000cc3fc000300030000cc3000003c03000033300000330c00000cc000000303⟩
def v7 : Doubles.Fields := lp4y4p0P 9 21 24 0x7fa3c201f7f50403ef6c081fffd01383bfb00c2df68438dfe20861fb0813f3fd910b4fea423b2f71047d032302dcf9890ff2fa223787f084ef856143ff1e848b7c6c113efc1830ded8a0a3ffe3024ffff2063ffbd014fbf7803
theorem proof7 : Sound w7 := Quick.quick_sound (D := d7) (V := v7) (E := e7) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e8 : Rep := lp4y4p0N 9 22 0x211048140508824091084411809044210a048220c050180a03
def d8 : Masks.Data := ⟨lp4y4p0C 16 0x58186757277636265515743483732380,24,8,0x145800a2050014580082230051140024430054030021a8008c18006184001115002262004185008a4800a260005418,lp4y4p0P 32 32 6 0xfddf0000feef0000f7fb0000fbf70000dfef0000efdf00007f7f0000bfbf000077ff0000bbff00005fff0000afff,lp4y4p0N 32 10 0xf0300000f003000033030000300c00000c30000003c00000030c000000cc000000c30000003c⟩
def v8 : Doubles.Fields := lp4y4p0P 9 21 24 0xff8c20077b70401b7ec0807bdd010607fb0010f7e84061eda0818ffc8107c7b1100d0fe4206c7f1041ec1a3006f9f8901fe6c2207d8d0841ff9e1406fe78480de9c11037b88301ffe20a07ff80241fbde0607b7e01417f7c03
theorem proof8 : Sound w8 := Quick.quick_sound (D := d8) (V := v8) (E := e8) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e9 : Rep := lp4y4p0N 9 22 0x21104814058084412048842208c044210a048220c050180a03
def d9 : Masks.Data := ⟨lp4y4p0C 19 0x58481857473776168545255434243323138230,24,8,0x40a42015401044821023082041025028c40044025022c8001509002804a044c10003288014190028848028448042222,lp4y4p0P 32 32 7 0xff7f0000ffbf0000fbbf0000f77f0000efd70000dfeb0000eeff0000ddff00007fff0000bfff0000b5fb00007af700009fff00006fff,lp4y4p0N 32 8 0xff000000c0300000333000000f3c00000c030000030f000000cc000000c3⟩
def v9 : Doubles.Fields := lp4y4p0P 9 21 24 0x77f1c201fffb0407f6bc081f7f9013836bb00c2ff28438dfea08e1ffc812d2fe9106cefe423f3ff104de036303fc7e890fd1fe221bc3f084fde3a143ff8f848b7a3c111bfb0830b7bc60a3fff1024fbf58063ff6a014deff403
theorem proof9 : Sound w9 := Quick.quick_sound (D := d9) (V := v9) (E := e9) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e10 : Rep := lp4y4p0N 9 23 0x422090280b0108824091084411809044210a048180a048180a03
def d10 : Masks.Data := ⟨lp4y4p0C 17 0x4818775747564655351574642483733360,24,6,0x1092800c21201212400089301409200864801211100c6020012130148880024a4009940,lp4y4p0P 32 32 5 0xffb00000ff700000fef00000fdf00000dff00000eff000007bf00000b7f00000b7f000007bf,lp4y4p0N 32 5 0xc300000030c000000f0000000cc00000003⟩
def v10 : Doubles.Fields := lp4y4p0P 9 21 24 0x3ff0c2007f770403ffbc080abfd010c1f7b0021efe840c7ef20831fec810f9fb91036776420f97e1043f80e300743f8903f8de220de1d0843ab1e14075c78483ff1c110ffe80303abe20a075f80243fdfa060fff70142fefc03
theorem proof10 : Sound w10 := Quick.quick_sound (D := d10) (V := v10) (E := e10) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e12 : Rep := lp4y4p0N 9 22 0x2110480b0108824091084411809044210a048220c050240c03
def d12 : Masks.Data := ⟨lp4y4p0C 19 0x88581877377646265525842414837363425160,24,10,0x509100824a040c410103060090a1024248022244019102040c500192200090a101490800490c018421018484042242022205045090014910041448,lp4y4p0P 32 32 9 0xfff7b000fffb7000fffbf000fff7f000fdfff000fefff000fefef000fdfdf000f71f6000fb2f9000dffff000effff000ebeff000d7dff0007ffdf000bffef000bbeff00077dff,lp4y4p0N 32 10 0xcf3c0000ccf03000cc00c00033cc300033c30000300f00003000f00003c33000003cc000003c3⟩
def v12 : Doubles.Fields := lp4y4p0P 9 21 24 0x7aa3c2017ff70407ffec080bfdd01281feb00e7fe48419f6ea08e6afc81363dd910f0ffa421e36f104f707e301fc6d890eb3da223f4fd084ebc56143ff1a048bf478112fde0830fdf820a3dfe3024feaf2063fffd014dff7803
theorem proof12 : Sound w12 := Quick.quick_sound (D := d12) (V := v12) (E := e12) (m0 := 3) (n0 := 6) lab tri (by decide +kernel)
theorem batch0 : Certified part0 := by
  intro i hi
  simp only [part0,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proof4
  · exact proof5
  · exact proof6
  · exact proof7
  · exact proof8
  · exact proof9
  · exact proof10
  · exact proof12
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0197
def lp4y4p1N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp4y4p1N bits n (z >>> bits)

def lp4y4p1P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp4y4p1P a b n (z >>> (a+b))

def lp4y4p1C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp4y4p1C n (z >>> 8)


end EflAux0197
open EflAux0197 (lp4y4p1N lp4y4p1P lp4y4p1C)
def e14 : Rep := lp4y4p1N 9 22 0x211048140580844120484411809044210a048220c050240c05
def d14 : Masks.Data := ⟨lp4y4p1C 19 0x78281867571756261675654434147313623150,24,7,0x1409204090904882102420a01924000488c04908802211100920a022190018083003150024604002950,lp4y4p1P 32 32 7 0x3dbf00003e7f00003ef700003dfb000037ef00003bdf00003b7f000037bf00001f1f00002f2f00001bff000027ff000027fb00001bf7,lp4y4p1N 32 10 0x3cf00000330c000030cc0000300300000f0000000c03000003c300000333000000fc0000000f⟩
def v14 : Doubles.Fields := lp4y4p1P 9 21 24 0x3f71c201fff704057fe4081fefd01381bfb00e3f728438ffea0863bdc813f1fd9107c3da423b17d104f583c303fe3d890db1aa223fe7f0847fa16143bf0c848bee3c113d7f1030ffeca0a3ffd2024beff20636de9014ffff803
theorem proof14 : Sound w14 := Quick.quick_sound (D := d14) (V := v14) (E := e14) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e18 : Rep := lp4y4p1N 9 22 0x2110481405808441204884218088421409044180a048180a03
def d18 : Masks.Data := ⟨lp4y4p1C 19 0x68581887672766563655451574342483636280,24,13,0x230a001094202041501082a02448800282300292201060501324002848201844404288100282a0182140221220044c8040618012144010922029090040918018640029120042640012805024488,lp4y4p1P 32 32 9 0x3ffd64b03ffe98703ffbdff03ff7eff03f77fff03fbbfff03fbfffb03f7fff7037fefff03bfdfff037dffff03beffff03b7ffff037bffff039fffff036fffff01fbfbbf02f7f77f,lp4y4p1N 32 13 0x3fc0f0303f0ccc3030fc0cc030030c000fc30c300f3f00300cc333c00c000f000300c0c000cf3300003c33300030f0c0000c33f⟩
def v18 : Doubles.Fields := lp4y4p1P 9 21 24 0x7fd9c200ffe90407f7fc081f7bd013817fb00c3efa8428affa08e3f7c813f1de910ec7ec423f1ff104ef80c303fe3e890ff87e221d63c084ffd1a141d7c4848beb1c112faf8830fbfc60a3ff79024ff7ba063eff6014dfefc03
theorem proof18 : Sound w18 := Quick.quick_sound (D := d18) (V := v18) (E := e18) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e20 : Rep := lp4y4p1N 9 22 0x21104814058084412048842208c0482210850240c050240a03
def d20 : Masks.Data := ⟨lp4y4p1C 19 0x88681847175646265535258464446353828170,24,8,0x1214400403302622001884202a104005290006290018c0401a104040a48011244004c9000104b010a30044c10028188,lp4y4p1P 32 32 5 0xfbff0000f7ff0000dffb0000eff70000e6ff0000d9ff00007fff0000bfff0000bdaf00007e5f,lp4y4p1N 32 9 0xcc000000c03c0000c0030000333c000030c00000300f00000c03000000cc0000003f⟩
def v20 : Doubles.Fields := lp4y4p1P 9 21 24 0x7ff34201fbf70406dfac080dfbd01382ffb00a7f568439ffe208e37ec813e3fd110b8f5a421e3bc104ff03c3035c7d890ed1ba222fc57084fb626143fe8e848ffe3c113b7e1830fedca0a3fef3024ffff2063fb7d014d7ff803
theorem proof20 : Sound w20 := Quick.quick_sound (D := d20) (V := v20) (E := e20) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e21 : Rep := lp4y4p1N 9 22 0x2110280b01088222108823012088421409044180a048180a03
def d21 : Masks.Data := ⟨lp4y4p1C 19 0x48382837271756461625158444248333235280,24,11,0x22a8004500904328001044902288400044b00865000092a04400b023280008145040688018441020930004149023210018141020432008432011141043208020886,lp4y4p1P 32 32 7 0x3ffff7003ffffb003d7fdb003ebfe70036f55e0039faad0015feff002afdff0015ebbf002ad77f002f11af001f225f000a9e7b00056db7,lp4y4p1N 32 7 0x3c0fc000303003000ccc0c000c3cfc0003cf300000c0030000033c⟩
def v21 : Doubles.Fields := lp4y4p1P 9 21 24 0x6d71c201fffb0407fb74081fffd01381b730062f7a8438fffa08e3ffc813f1fe910d43b6422b1fb104af82e303fe360907e97e223f67e084fb43a143ff8f848ffe3c113fff0830fdfc20a1fbd1024affea0635eec014fb5fc03
theorem proof21 : Sound w21 := Quick.quick_sound (D := d21) (V := v21) (E := e21) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e22 : Rep := lp4y4p1N 9 22 0x2110480b0108824091084411809044210a048220c050240c03
def d22 : Masks.Data := ⟨lp4y4p1C 19 0x68382867271776168565255424632313628150,24,7,0x18c01041092003105028c40002123025208002213018488020894012421013005020a120054a002810a,lp4y4p1P 32 32 8 0x3feb00003fd700003ebf00003d7f0000377f00003bbf000035ff00003aff00001ff700002ffb00001dff00002eff00002fdf00001fef00002bfb000017f7,lp4y4p1N 32 5 0x30c000000c300000030c000000f000000003⟩
def v22 : Doubles.Fields := lp4y4p1P 9 21 24 0x77e3c201afe70407ffec081f7f901283ffb00e37f28438fbe208e1ffc813f3fd9106cbb24235357104fa06e302fc7d890fd1fa223fc7f084fde76142ff9e8486fa34113ffa1030fff8a0a2ffe3024d7d52063fffd014fafe803
theorem proof22 : Sound w22 := Quick.quick_sound (D := d22) (V := v22) (E := e22) (m0 := 3) (n0 := 6) lab tri (by decide +kernel)

def e23 : Rep := lp4y4p1N 9 23 0x422090280b0108824091084411809044210a048220c050240a03
def d23 : Masks.Data := ⟨lp4y4p1C 17 0x3828186757563616857535847483537261,24,9,0x68a000030700884a0014a101122200485100851100222600884a0102250128a000511100a8a0005418010889008264001258006504,lp4y4p1P 32 32 7 0x3fbe70003f7db0003dd7b0003eeb700037f7f0003bfbf000359ff0003a6ff0003bedb00037de700015bfb0002a7f70001a6ff000259ff,lp4y4p1N 32 9 0x3c30c00033cc0000333cc00030f0c00030cf00000f30c0000cf0c0000c0f000000003⟩
def v23 : Doubles.Fields := lp4y4p1P 9 21 24 0x1fb0c2003ff904013fd40807daf010a0ffb001977a840e76b20839eda810f86a9103e2d8420f8ff9042fc1e300f31c8903fc7c220ef1f08437b9a1407dc70483cf96110fff88302ffe40a07dd98243fff8060bffe81437bfc03
theorem proof23 : Sound w23 := Quick.quick_sound (D := d23) (V := v23) (E := e23) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e24 : Rep := lp4y4p1N 9 23 0x422090280b01088240910844118090441409044180a048180a03
def d24 : Masks.Data := ⟨lp4y4p1C 17 0x6848387757176646652515443424832380,24,7,0x1021300546000a4480049030120a4000b1200630800945000910c010063005103008494012250004c24,lp4y4p1P 32 32 5 0x3eff00003dff000037fb00003bf7000039bf0000367f00001f6f00002f9f00002fdf00001fef,lp4y4p1N 32 9 0x3cc00000303c0000300300000f0300000ccc00000c30000003300000030c000000c3⟩
def v24 : Doubles.Fields := lp4y4p1P 9 21 24 0xffcc2006f7f0401fbac0805ffd010e0bab0028bbe840e3fd208185fc810f4ff9103b3fe420dcf71043dc0e300ef1f8902f83e220ff1f0843ff841407d638483bf8c1107d7c8303dff20a0beec02437fde060ffba0143ef7c03
theorem proof24 : Sound w24 := Quick.quick_sound (D := d24) (V := v24) (E := e24) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e25 : Rep := lp4y4p1N 9 23 0x422090160211048122108823012088421409044180a048180a03
def d25 : Masks.Data := ⟨lp4y4p1C 17 0x8848284717766636857554442483731361,24,8,0x83440060890062c00009230124420012250088490122140081150122820088430051240052210084980120c2005504,lp4y4p1P 32 32 8 0xfffb0000fff70000feef0000fddf0000debf0000ed7f0000ebff0000d7ff000077ff0000bbff00005fbf0000af7f0000bd7f00007ebf0000afff00005fff,lp4y4p1N 32 9 0xf3c00000c30c0000300c00000fc000000f3000000f0c000000cc0000003c00000003⟩
def v25 : Doubles.Fields := lp4y4p1P 9 21 24 0x1ef8c2006ef70401fff40807f7f010e0dfb0019dee840e3bd20839bfe810a8ef910363dc420787b9043f81e300ff1f8902bcbc220fd3f0843df1a1407f430483ee16110fdf80303ff600a0afe88243fbfc060dff78143dff803
theorem proof25 : Sound w25 := Quick.quick_sound (D := d25) (V := v25) (E := e25) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)
theorem batch1 : Certified part1 := by
  intro i hi
  simp only [part1,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proof14
  · exact proof18
  · exact proof20
  · exact proof21
  · exact proof22
  · exact proof23
  · exact proof24
  · exact proof25
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join batch0 batch1)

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY4.Words
