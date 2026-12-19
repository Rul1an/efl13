module
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Base
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY0.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false

namespace EflAux0233
def lp3y0p4N (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % (2 ^ bits)) :: lp3y0p4N bits n (z >>> bits)

def lp3y0p4P (a b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % (2 ^ a), (z >>> a) % (2 ^ b)) :: lp3y0p4P a b n (z >>> (a+b))

def lp3y0p4C : Nat → Nat → List (Fin 13 × Fin 9)
  | 0, _ => []
  | n+1, z =>
    (⟨(z % 16) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((z >>> 4) % 16) % 9, Nat.mod_lt _ (by decide)⟩) :: lp3y0p4C n (z >>> 8)


end EflAux0233
open EflAux0233 (lp3y0p4N lp3y0p4P lp3y0p4C)
def e32 : Rep := lp3y0p4N 9 25 0x1088240a02c0502210882409409044211046028110843014090440a03
def d32 : Masks.Data := ⟨lp3y0p4C 16 0x78281867177655458424832332123180,24,8,0x8198003242009094004e08004584003242008a41002198008066003411004d08003241008066003209008898004506,lp3y0p4P 32 32 9 0xfffe0000fffd0000ffbb0000ff770000fdff0000feff0000fed70000fdeb0000fe7f0000fdbf0000df6f0000ef9f0000eff70000dffb000077fd0000bbfe0000baff000075ff,lp3y0p4N 32 10 0xc3300000c30c00003330000030cc0000300300000cc000000c3000000303000000fc000000c3⟩
def v32 : Doubles.Fields := lp3y0p4P 9 21 27 0x3b9f08007f9c1003eb90200f7f4041475ec00722f2801cf8a8807379a101cbfa82031ff2041a6765007d679201f6a444075fe9081f3fc4103c1f8c01a9962807e798901795a220767f0841de1e1807e998501fc7a1207f9a0441ff9c0905fd10141aff003
theorem proof32 : Sound w32 := Quick.quick_sound (D := d32) (V := v32) (E := e32) (m0 := 3) (n0 := 5) lab tri (by decide +kernel)

def e33 : Rep := lp3y0p4N 9 25 0x1088240a02c0502210882409409044211046028120843014090441203
def d33 : Masks.Data := ⟨lp3y0p4C 16 0x88683877673685552414136242713170,24,10,0x894200223100819200464800508a002231008c440042a8005142002a8800845400422a008033005580009092002a4400853000088b005540002a24,lp3y0p4P 32 32 10 0xffffd000ffffe000ff77f000ffbbf000ffb5e000ff7ad000fddff000feeff000fbff7000f7ffb000deeff000eddff000ebfef000d7fdf00073eaf000b3d5f000475fb0008baf7000bfbff0007f7ff,lp3y0p4N 32 11 0xf330c000ccc30000c0303000c00f3000c003c0003c3c000030c300000f3300000cc0300003003000000cc⟩
def v33 : Doubles.Fields := lp3y0p4P 9 21 27 0x3dbf08007f141003ef30200ffb4041c7eec00723fa80187ba88073c3a101cdf282032ff2040f27e50075ed1201f6ce44059f49081f5fc410761d0c01f9ae2806c728901f9f22205a7708416e1e1807f138501fe621206d9e0441febc0907ff30141ff3003
theorem proof33 : Sound w33 := Quick.quick_sound (D := d33) (V := v33) (E := e33) (m0 := 3) (n0 := 9) lab tri (by decide +kernel)
theorem batch4 : Certified part4 := by
  intro i hi
  simp only [part4,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact proof32
  · exact proof33
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY0.Words
