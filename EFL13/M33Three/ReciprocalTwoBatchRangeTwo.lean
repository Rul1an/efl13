module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Bridge
public import EFL13.M33Three.ReciprocalTwoBatchReuse24
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Geometry (Family count)
open EFL13Completion Walk8 Mono39
open EFL13M33Three.Vacancy (outer)

def TwoTail := ∀ n : ℕ, 7 ≤ n → n ≤ 11 → OddTwo.Cover n
theorem twoRoute (first : OddTwo.Cover 6) (tail : TwoTail)
    {F : Family} {L : LL.Line} (S : Quad F L) (n : (outer F L).card = 2)
    (meet : Crossing F L) (hi : count F 3 ≤ 13) : Colorable F := by
  have lo := S.many
  by_cases h : count F 3 = 8
  · exact OddTwo.close S n meet h first
  exact OddTwo.close (n := count F 3 - 2) S n meet (by omega) (tail _ (by omega) (by omega))

theorem directShort (first : OddTwo.Cover 6) (tail : TwoTail) (triples : MaxBank 3 c3) :
    ShortCross := by
  apply shortOfTwoThree (twoRoute first tail)
  intro Q A S n h b
  exact S.viaOddMax (by omega) n (retainCross (stage3 S) n h) triples

end EFL13M33Three.QuadNine
