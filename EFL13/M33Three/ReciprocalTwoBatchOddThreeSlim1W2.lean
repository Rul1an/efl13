module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2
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

def edges : List ℕ := [12, 40, 72, 130, 257, 3, 20, 48, 65, 160, 5, 10, 18, 36, 68, 129, 192, 258, 264, 272, 66, 6, 9, 17, 33, 34, 80]
def p : List Cell := [(0, 0), (1, 4), (2, 2), (2, 8), (3, 1), (3, 5), (4, 3), (5, 2), (5, 4), (6, 0), (6, 2), (7, 3), (7, 4), (7, 8), (8, 0), (8, 2), (8, 8)]
theorem basicp : SlimCells.basic roots w2 p = true := by decide +kernel
theorem many2 : 3 ≤ (singles (base roots) (colour w2) 6).card :=
  threeAvailable (r:=roots) (w:=w2) (u:=6) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem many3 : 3 ≤ (singles (base roots) (colour w2) 7).card :=
  threeAvailable (r:=roots) (w:=w2) (u:=7) (i:=3) (j:=5) (k:=9)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2
