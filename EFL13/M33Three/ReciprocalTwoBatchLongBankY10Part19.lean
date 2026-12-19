module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY10Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY10.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0021
def lp5y10p19N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp5y10p19N bits n (z >>> bits)

def lp5y10p19P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp5y10p19P a b n (z >>> (a+b))

def lp5y10p19C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp5y10p19C n (z >>> 8)


end EflAux0021
open EflAux0021 (lp5y10p19N lp5y10p19P lp5y10p19C)
def e187 : Rep := lp5y10p19N 9 21 0x10280a4110482210882301208842180a048220c050240c05
def d187 : Masks.Data := ⟨lp5y10p19C 18 0x584828187767478656265545544423721140,24,10,0x518100244a00618102080e00906400248a00a48100520c00448900924401218202141400924400612100409c001162020c06006190009203006460,lp5y10p19P 32 32 9 0xffffe000ffffd000ff5bb000ffa77000fbf57000f7fab000fb7bf000f7b7f000ddfef000eefdf000eef7f000ddfbf00077fff000bbfff0005ffff000affff000aebff0005d7ff,lp5y10p19N 32 8 0xc0003000300f00003000c0000fc030000c30000003cc000000c30000000c3⟩
def v187 : Doubles.Fields := lp5y10p19P 9 21 21 0x5ffb0201dff40468d8e901e1fba207d1ee48178551107f1fa421ec7d1047fe1e301f79d8907f67a221bf1b08477f8a181fde58507bf92121f7e70443faa60c17bd20287ffec091bf7881877ff005
theorem proof187 : Sound w187 := Quick.quick_sound (D := d187) (V := v187) (E := e187) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e188 : Rep := lp5y10p19N 9 21 0x10280a4110482210882301208842180a048220c050240c05
def d188 : Masks.Data := ⟨lp5y10p19C 21 0x684838188767573756367565258473636281115020,24,5,0x3124008890208224810440504115003042200814a080885004885023410,lp5y10p19P 32 32 7 0x3fb000003f7000003d7000003eb000003ef000003df0000037f000003bf000003bf0000037f000001ff000002ff000002ff000001ff,lp5y10p19N 32 5 0x3300000030c000000f0000000cc00000003⟩
def v188 : Doubles.Fields := lp5y10p19P 9 21 21 0x35fe30207fba406c3efe90f0f4f223dce2e48bf3f7911ecb8642ff1de107f50fa30f7c338937a1e622bfc7e087bfe3618debb7853ff666127bea6047f5f1a0cbffc982b7af3809fff7101bbffd005
theorem proof188 : Sound w188 := Quick.quick_sound (D := d188) (V := v188) (E := e188) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem batch19 : Certified part19 := by
  intro i hi
  simp only [part19,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact proof187
  · exact proof188
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY10.Words
