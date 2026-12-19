module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY9Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY9.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0165
def lp5y9p10N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp5y9p10N bits n (z >>> bits)

def lp5y9p10P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp5y9p10P a b n (z >>> (a+b))

def lp5y9p10C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp5y9p10C n (z >>> 8)


end EflAux0165
open EflAux0165 (lp5y9p10N lp5y9p10P lp5y9p10C)
def e95 : Rep := lp5y9p10N 9 21 0x108823010882409208441180a044210a048220c050240c05
def d95 : Masks.Data := ⟨lp5y9p10C 21 0x887868284737766636554525241473826241114030,24,8,0x814241009481108c00445040412820825040441090822060881060122a010c4100500c11081420928200502a0022405,lp5y9p10P 32 32 11 0xfff70000fffb0000fffb0000fff70000ffdf0000ffef0000ff7f0000ffbf0000ffbf0000ff7f0000fdff0000feff0000fbff0000f7ff0000d6ff0000e9ff00006fff00009fff0000bfef00007fdf00003fff00003fff,lp5y9p10N 32 9 0xf0300000cf000000c30c0000c0cc00003f3000000fc3000003cc0000003c00000033⟩
def v95 : Doubles.Fields := lp5y9p10P 9 21 21 0x3ef7f080b7e7413819fec0f3be7a12c7f6682d2ff6207f1e7648fc3f9909f1fb841fb03f0c37a35e287f8e988af637821bdf078537bcc612ffb3e047df70a0cfb7d902bbf97809efe6181bffe9005
theorem proof95 : Sound w95 := Quick.quick_sound (D := d95) (V := v95) (E := e95) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e96 : Rep := lp5y9p10N 9 21 0x108823010882409208441180a044210a048220c050240c05
def d96 : Masks.Data := ⟨lp5y9p10C 18 0x382818572717461635258434247323725140,24,9,0x2051100488c014045008a9002118101044600c14402108a024430011043021103010a8401044600ca08014484008a3000a203021910,lp5y9p10P 32 32 8 0x3ff7b0003ffb70003f6df0003f9ef0003dfef0003efdf00036bf7000397fb0003bdff00037eff0003bbff000377ff00017fff0002bfff0002ffff0001ffff,lp5y9p10N 32 11 0x3c00c000333c000030c03000300cf0000ccc30000c03c00003f0000003cf0000030c300000c3c00000303⟩
def v96 : Doubles.Fields := lp5y9p10P 9 21 21 0x7fcb0803fbdc10707fec00c6dda1071fd2821c7bf2047e6ce480f8de9085a5ac411b40f8c07f9ce281fe3e8887f9d4211ff8d8507ee38121df8e0447efc40c1b5f28283fb4c0916f688186d7f405
theorem proof96 : Sound w96 := Quick.quick_sound (D := d96) (V := v96) (E := e96) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch10 : Certified part10 := by
  intro i hi
  simp only [part10,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact proof95
  · exact proof96
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY9.Words
