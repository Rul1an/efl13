module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12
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

def edges : List ℕ := [12, 40, 68, 80, 192, 257, 258, 9, 17, 18, 34, 36, 130, 272, 6, 65, 129, 160, 264, 5, 10, 20, 48, 72, 33, 66, 3]
def p : List Cell := [(0, 1), (1, 4), (2, 0), (2, 1), (3, 7), (3, 8), (4, 2), (4, 7), (5, 0), (5, 8), (6, 2), (6, 6), (7, 1), (7, 2), (8, 0), (8, 4), (8, 8)]
theorem basicp : SlimCells.basic roots w12 p = true := by decide +kernel
theorem many12 : 3 ≤ (singles (base roots) (colour w12) 3).card :=
  threeAvailable (r:=roots) (w:=w12) (u:=3) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem many13 : 3 ≤ (singles (base roots) (colour w12) 5).card :=
  threeAvailable (r:=roots) (w:=w12) (u:=5) (i:=5) (j:=6) (k:=9)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12
