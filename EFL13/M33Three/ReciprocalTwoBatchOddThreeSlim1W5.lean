module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5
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

def edges : List ℕ := [264, 40, 48, 68, 80, 3, 9, 18, 34, 65, 160, 192, 272, 6, 12, 33, 36, 72, 130, 257, 258, 5, 17, 66]
def p : List Cell := [(0, 2), (1, 2), (2, 7), (2, 8), (3, 1), (3, 5), (4, 0), (4, 1), (5, 1), (5, 3), (6, 1), (6, 6), (7, 2), (7, 7), (7, 8), (8, 6), (8, 7), (8, 8)]
theorem basicp : SlimCells.basic roots w5 p = true := by decide +kernel
theorem many5 : 3 ≤ (singles (base roots) (colour w5) 4).card :=
  threeAvailable (r:=roots) (w:=w5) (u:=4) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5
