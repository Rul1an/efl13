module
public import EFL13.M33Three.ReciprocalTwoBatchOddFastRows
@[expose] public section
namespace EFL13M33Three.QuadNine.OddFour.Tables
open OddThree.OrbitRows Bundles
variable {r : Rep} (K : Slim.Kit r) (data : ℕ → List ℕ)

def fastBits (n k : ℕ) := scatter 1 ((fastRows r n).map (K.quick k))

theorem fastBitsEq (n : ℕ) : fastBits K n = K.bits n := by
  funext k
  unfold fastBits
  rw [fastRowsEq]
  rfl

theorem validateFast {n i : ℕ} {v : List ℕ}
    (h : Memo.valid (fastBits K n) i v = true) : Memo.valid (K.bits n) i v = true := by
  rwa [fastBitsEq] at h

def fastPart (b c d : ℕ) (t : Rep) (gs : List (List ℕ)) (z : ℕ) : Bool :=
  (gs.all fun g => g.all (K.flag t) &&
    unionBits (fun k => cached K data d k *
      Memo.stride (fastRows r d).length (fastRows r c).length (cached K data c k)) g ==
      2^((fastRows r d).length * (fastRows r c).length)-1) &&
    unionBits (common (cached K data b) (fastRows r b).length) gs == z


theorem fastPartEq (b c d : ℕ) (t : Rep) (gs : List (List ℕ)) (z : ℕ) :
    fastPart K data b c d t gs z = part K data b c d t gs z := by
  simp only [fastPart,part,fastRowsEq]

theorem fullFast {b z : ℕ} (h : 2^(fastRows r b).length - 1 = z) :
    2^(rows r b).length - 1 = z := by
  rwa [fastRowsEq] at h

end EFL13M33Three.QuadNine.OddFour.Tables
