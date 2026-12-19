module
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15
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

def edges : List ℕ := [40, 48, 257, 3, 9, 18, 33, 68, 192, 264, 6, 36, 66, 272, 12, 20, 65, 80, 130, 160, 258, 5, 10, 17, 34, 72, 129]
def p : List Cell := [(0, 0), (1, 2), (2, 1), (2, 7), (3, 1), (3, 5), (4, 2), (4, 5), (5, 4), (5, 5), (6, 5), (7, 2), (7, 7), (8, 1), (8, 4), (8, 7)]
def pA : List Cell := [(0, 0), (1, 2), (2, 1), (2, 7), (3, 1), (3, 5), (4, 2), (4, 5), (5, 4), (5, 5), (6, 5), (6, 8), (7, 2), (7, 7), (8, 1), (8, 4), (8, 7)]
def pB : List Cell := [(0, 0), (1, 2), (2, 1), (2, 7), (3, 1), (3, 5), (4, 2), (4, 5), (5, 4), (5, 5), (6, 5), (7, 2), (7, 6), (7, 7), (8, 1), (8, 4), (8, 7)]
theorem basicpA : SlimCells.basic roots w15 pA = true := by decide +kernel
theorem many15 : 3 ≤ (singles (base roots) (colour w15) 3).card :=
  threeAvailable (r:=roots) (w:=w15) (u:=3) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem many16 : 3 ≤ (singles (base roots) (colour w15) 6).card :=
  threeAvailable (r:=roots) (w:=w15) (u:=6) (i:=3) (j:=6) (k:=9)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem basicpB : SlimCells.basic roots w15 pB = true := by decide +kernel
theorem many17 : 3 ≤ (singles (base roots) (colour w15) 8).card :=
  threeAvailable (r:=roots) (w:=w15) (u:=8) (i:=3) (j:=5) (k:=6)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15
