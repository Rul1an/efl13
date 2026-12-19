module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10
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

def edges : List ℕ := [160, 272, 20, 68, 72, 129, 130, 258, 10, 17, 33, 65, 192, 264, 5, 6, 9, 12, 34, 36, 48, 257, 18, 66]
def p : List Cell := [(0, 3), (1, 6), (2, 4), (2, 6), (3, 2), (3, 6), (4, 5), (4, 8), (5, 4), (5, 8), (6, 2), (6, 7), (7, 1), (7, 2), (7, 5), (8, 4), (8, 7), (8, 8)]
theorem basicp : SlimCells.basic roots w10 p = true := by decide +kernel
theorem many10 : 3 ≤ (singles (base roots) (colour w10) 0).card :=
  threeAvailable (r:=roots) (w:=w10) (u:=0) (i:=5) (j:=6) (k:=9)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10
