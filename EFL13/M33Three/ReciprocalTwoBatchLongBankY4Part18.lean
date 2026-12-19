module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY4.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0103
def lp5y4p18N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp5y4p18N bits n (z >>> bits)

def lp5y4p18P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp5y4p18P a b n (z >>> (a+b))

def lp5y4p18C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp5y4p18C n (z >>> 8)


end EflAux0103
open EflAux0103 (lp5y4p18N lp5y4p18P lp5y4p18C)
def e185 : Rep := lp5y4p18N 9 21 0x108822411084409409044210a0482210848220a048180a03
def d185 : Masks.Data := ⟨lp5y4p18C 21 0x683828775727763626654525743424836372428170,24,6,0x110981020070042940884030123101014030020531115000420130909041084880a0844,lp5y4p18P 32 32 6 0xff700000ffb00000feb00000fd700000d7f00000ebf00000edf00000def00000bbf0000077f000002ff000001ff,lp5y4p18N 32 4 0xc0c0000030c000000f000000003⟩
def v185 : Doubles.Fields := lp5y4p18P 9 21 21 0x37d8d0817ff9c138fc3a90a2fa7a238ffe68463bf7207f147650fc7e7921f0fc644f47fe90bde39e28ff8e8893b61e822be8bf085fec5a12f7f1f0476db1a0affde5026fbee206db6d9017ffff803
theorem proof185 : Sound w185 := Quick.quick_sound (D := d185) (V := v185) (E := e185) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e186 : Rep := lp5y4p18N 9 21 0x108822411084409409044210a0482210848220a048180a03
def d186 : Masks.Data := ⟨lp5y4p18C 21 0x584838472717863626856545847444833382624180,24,8,0x1204810128060088160412a00920a010844110a2010508821023040894800542800818140824a0101114049802114440,lp5y4p18P 32 32 8 0xfff70000fffb0000ff7f0000ffbf0000feff0000fdff0000f9ef0000f6df0000dffb0000eff700007f9f0000bf6f00006fff00009fff0000b7ff00007bff,lp5y4p18N 32 6 0xcf000000c03c000030cc0000303000000ccc00000003⟩
def v186 : Doubles.Fields := lp5y4p18P 9 21 21 0x6ff9f081ffb9c130bc5e90e3de5a218ffe684e3fbf207e1c7e507c7e7922b1b6244fc7be90bfe29e28fb8f9891fe3fa22de8f7087ff472127ff1f047ddf9a0aafec60277bfc206f77f9017efff803
theorem proof186 : Sound w186 := Quick.quick_sound (D := d186) (V := v186) (E := e186) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)
theorem batch18 : Certified part18 := by
  intro i hi
  simp only [part18,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact proof185
  · exact proof186
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY4.Words
