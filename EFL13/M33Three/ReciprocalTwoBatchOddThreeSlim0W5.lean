module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5
open Finset LL NineRows
open OddTwo.Small (colour)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open LongRows.Doubles (present present_mem)
private theorem threeAvailable {r : Rep} {w i j k : ℕ} {u : Shade}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : present r w u i = true) (b : present r w u j = true)
    (c : present r w u k = true) :
    3 ≤ (singles (base r) (colour w) u).card := by
  obtain ⟨hi,mi⟩ := present_mem a
  obtain ⟨hj,mj⟩ := present_mem b
  obtain ⟨hk,mk⟩ := present_mem c
  exact Finset.two_lt_card_iff.mpr ⟨_,_,_,hi,hj,hk,
    fun h => ij (mi.symm.trans ((congrArg EFLOuter.mask h).trans mj)),
    fun h => ik (mi.symm.trans ((congrArg EFLOuter.mask h).trans mk)),
    fun h => jk (mj.symm.trans ((congrArg EFLOuter.mask h).trans mk))⟩

def edges : List ℕ := [24, 136, 260, 20, 34, 48, 68, 129, 130, 264, 3, 9, 18, 40, 65, 80, 160, 192, 257, 258, 17, 36, 66, 132, 5]
def p : List Cell := [(0, 0), (1, 4), (2, 3), (3, 1), (3, 6), (4, 6), (4, 8), (5, 0), (5, 5), (6, 5), (6, 6), (7, 2), (7, 3), (8, 0), (8, 2), (8, 5)]
theorem basicp : SlimCells.basic roots w5 p = true := by decide +kernel
theorem many5 : 3 ≤ (singles (base roots) (colour w5) 7).card :=
  threeAvailable (r:=roots) (w:=w5) (u:=7) (i:=3) (j:=5) (k:=9)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5
