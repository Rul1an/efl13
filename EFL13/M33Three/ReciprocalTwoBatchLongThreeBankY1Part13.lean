module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0243
def lp3y1p13N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp3y1p13N bits n (z >>> bits)

def lp3y1p13P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp3y1p13P a b n (z >>> (a+b))

def lp3y1p13C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp3y1p13C n (z >>> 8)


end EflAux0243
open EflAux0243 (lp3y1p13N lp3y1p13P lp3y1p13C)
def e104 : Rep := lp3y1p13N 9 25 0x1108440a02c0502090250241108441180a048210a048180a048180a03
def d104 : Masks.Data := ⟨lp3y1p13C 16 0x68381837271776554584642372126130,24,9,0x48c4002039004a2400044b008449004906004b04002093008489001350004a24003142008885004438008449002292004b04003058,lp3y1p13P 32 32 11 0x3fffd0003fffe0003f7f70003fbfb0003f9fe0003f6fd0003de6f0003ed9f000377ff0003bbff00035fff0003afff00036ffb00039ff70003bfbf00037f7f0001ffdf0002ffef0001ffef0002ffdf0002fd7f0001febf,lp3y1p13N 32 9 0x3c03c00033030000303330000f3300000f0c000000cc000000c300000030c000000c3⟩
def v104 : Doubles.Fields := lp3y1p13P 9 21 27 0x3e3f1000fd7c2003beb0200f7f4041c1fec00312ea801c6fa82071df2041b33650056f71201fae64407ede9080fbb8410570f0c01b4d62807f198901fcfa2207e3b0841fd261407bc68481ff3c1103fe08301fdda0a07fb702415fe00607bf10141b7f003
theorem proof104 : Sound w104 := Quick.quick_sound (D := d104) (V := v104) (E := e104) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)
theorem batch13 : Certified part13 := by
  intro i hi
  simp only [part13,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl
  · exact proof104
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Words
