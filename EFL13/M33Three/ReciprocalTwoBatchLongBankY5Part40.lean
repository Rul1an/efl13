module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0124
def lp5y5p40N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp5y5p40N bits n (z >>> bits)

def lp5y5p40P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp5y5p40P a b n (z >>> (a+b))

def lp5y5p40C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp5y5p40C n (z >>> 8)


end EflAux0124
open EflAux0124 (lp5y5p40N lp5y5p40P lp5y5p40C)
def e372 : Rep := lp5y5p40N 9 21 0x1088240a02c0502110250211045024110602812048180a03
def d372 : Masks.Data := ⟨lp5y5p40C 18 0x482887773756163515742433231312716160,24,9,0x82c401311000048d0181120012c10228220152020289400120150242c00131080244820240c8008921008921005412022094009242,lp5y5p40P 32 32 8 0x3ffaf0003ff5f0003d7ff0003ebff0003dbff0003e7ff00036fdb00039fe70003beff00037dff0001e7bf0002db7f0002fdf70001fefb0002f97f0001f6bf,lp5y5p40N 32 12 0x3f0030003c3c30003c00c00030cc3000303300000c3300000c0cc00003cf0000033c0000033030000303f00000c0c⟩
def v372 : Doubles.Fields := lp5y5p40P 9 21 21 0x1df1f0805f79c100fff30206ddf40420ffec010cafa8063fe884187ff2047847e50173ac90874df4411dc458a07d3ee240fcfc8887fc18180ff3b8507dcf2120ffc70247b7620617fab0147ebc003
theorem proof372 : Sound w372 := Quick.quick_sound (D := d372) (V := v372) (E := e372) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e373 : Rep := lp5y5p40N 9 21 0x1088240a02c0502110250211045024110602812048180a03
def d373 : Masks.Data := ⟨lp5y5p40C 21 0x682847277656267565554424148333237242418050,24,6,0x9144002019410a2080d090004505012010603148004a202041281088412090902106048,lp5y5p40P 32 32 8 0xff700000ffb00000ffb00000ff700000fdf00000fef00000f7f00000fbf00000fbf00000f7f00000dff00000eff00000eff00000dff000003ef000003df,lp5y5p40N 32 6 0xf0000000c0300000303000000f0000000cc0000003c⟩
def v373 : Doubles.Fields := lp5y5p40P 9 21 21 0xeee3d083ff73c10dbfd7023ffde40707dfec0ce3dfa832efcc84c6ff6207c717e50f1fbc909c5ff841fe30f8a3f8eca24ac2ed88bdb01e187f473853ee1f412dfd88027fff4606adee2017ffdf003
theorem proof373 : Sound w373 := Quick.quick_sound (D := d373) (V := v373) (E := e373) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e374 : Rep := lp5y5p40N 9 21 0x1088240a02c0502110250211045024110602812048180a03
def d374 : Masks.Data := ⟨lp5y5p40C 21 0x782818876727863626753544341483531382724170,24,8,0x4c4020908881080c20214241120220411090004a31112400481410a22201080a8094a001080a2042209020912094600,lp5y5p40P 32 32 8 0xffef0000ffdf0000feff0000fdff0000f5d70000faeb0000fb3f0000f73f0000dfff0000efff0000effb0000dff700007fff0000bfff0000afff00005fff,lp5y5p40N 32 11 0xfc000000f33c0000cf3c0000c00300003f0c000033c300003333000030cc00000f0300000cc3000000f0⟩
def v374 : Doubles.Fields := lp5y5p40P 9 21 21 0x7b51f0817ff9c1037f6b021ffef40701edec0e39efa838fbe284e2d7f205f08f450fc7ee90bd1ffc41bb1c78a37e6c624f79fe88bdf81e18ffe29852ed8fa12ffec6027fb5e206bb7f90177fed803
theorem proof374 : Sound w374 := Quick.quick_sound (D := d374) (V := v374) (E := e374) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e375 : Rep := lp5y5p40N 9 21 0x1088240a02c0502110250211045024110602812048180a03
def d375 : Masks.Data := ⟨lp5y5p40C 21 0x783818877727664616352574643473632382127150,24,9,0x48a080a0106048a080925000420a20a044110242404880904290208421410a9000440c81040940a040308c0440200930429080a0601,lp5y5p40P 32 32 11 0x3ffdf0003ffef0003fbfe0003f7fd0003dff70003effb0003df7f0003efbf0003ed6f0003de9f0003eeff0003ddff00037fbb0003bf7700037daf0003be5f0001fffb0002fff70002b7ff00017bff0002bbff000177ff,lp5y5p40N 32 9 0x3fc030003f30f0003cf030003c3c0000303cc0000f0c30000333300000cc00000003c⟩
def v375 : Doubles.Fields := lp5y5p40P 9 21 21 0x3ff0f081eff9c106f7db021df6f40680efec0c31fda8387da684e2fff207e10de50ec7fa909d1b7841fe9c78a1de36224fd96e88b7d81618ffe39053fb8fa12bfb87026feee206fbdf10177dff003
theorem proof375 : Sound w375 := Quick.quick_sound (D := d375) (V := v375) (E := e375) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e376 : Rep := lp5y5p40N 9 21 0x1088240a02c0502110250211045024110602812048180a03
def d376 : Masks.Data := ⟨lp5y5p40C 21 0x584867271736267555258474647363531281515030,24,5,0x54111281800052480c8480090a020220540281900012490c2420110901,lp5y5p40P 32 32 9 0x3fe000003fd000003f7000003fb000003fb000003f7000003df000003ef000003ef000003df0000037f000003bf000003bf0000037f000001ff000002ff000002ff000001ff,lp5y5p40N 32 6 0x30c00000303000000f0000000c30000003c00000033⟩
def v376 : Doubles.Fields := lp5y5p40P 9 21 21 0xb6e3f083eeb7c107fd67023fdfa40505fb2c0c61fba821ffde84c6ebe206e71fe50f8eb990b67d7841fa38f0a378d5e24be3f988bdf01e187f464853b61e612bff8e027effc406edbf6017dffc003
theorem proof376 : Sound w376 := Quick.quick_sound (D := d376) (V := v376) (E := e376) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)
theorem batch40 : Certified part40 := by
  intro i hi
  simp only [part40,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact proof372
  · exact proof373
  · exact proof374
  · exact proof375
  · exact proof376
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Words
