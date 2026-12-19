module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim2
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.W0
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

def edges : List ℕ := [96, 48, 65, 68, 258, 3, 10, 12, 18, 132, 144, 264, 5, 9, 24, 40, 66, 129, 130, 257, 20, 33, 36, 6]
def p : List Cell := [(0, 2), (1, 5), (2, 7), (3, 7), (3, 8), (4, 6), (4, 7), (5, 5), (5, 6), (6, 3), (6, 4), (6, 7), (7, 2), (7, 6), (7, 8), (8, 0), (8, 2), (8, 8)]
theorem basicp : SlimCells.basic roots w0 p = true := by decide +kernel
theorem many0 : 3 ≤ (singles (base roots) (colour w0) 1).card :=
  threeAvailable (r:=roots) (w:=w0) (u:=1) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.W0
