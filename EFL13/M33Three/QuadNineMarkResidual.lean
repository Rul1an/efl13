module
public import EFL13.M33Three.QuadNineMarkShapes
public import EFL13.M33Three.QuadNineMarkReady
public import EFL13.M33Three.QuadNineDuoBound
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
variable {F : Family} {L : Line}

def Case4432 (F : Family) (L : Line) :=
  (∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ Disjoint M N) ∧ ∀ P : Order4 F L, Tail4432 P

theorem Quad.only4432 (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) (fail : ¬Colorable F) : Case4432 F L :=
  S.fiveWithBank total n Stripe3.Mark512.solved fail

theorem Quad.fiveThreeShort (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) (P : Order4 F L) (shape : ThreeShort.Shape P) :
    Colorable F := by
  by_contra fail
  have one := (S.only4432 total n fail).2 P 1
  have two := shape 1
  simp at one two
  omega

theorem Quad.window18 (S : Quad F L) (total : count F 3 = 18) (fail : ¬Colorable F) :
    ((outer F L).card = 5 ∧ Case4432 F L ∨ (outer F L).card = 6 ∨ (outer F L).card = 7) ∧
    11 ≤ (Anc F L).card ∧ (Anc F L).card ≤ 13 ∧ Crossing F L ∧ (LowAnchor F L ∨ Hub F L) := by
  obtain ⟨cases',_,_,cr,ln⟩ := S.residualRows (by omega) (by omega) fail
  have lo : 4 < (outer F L).card := by
    by_contra! h
    exact fail (eighteenAtMostFour S.g.size S.g.linear S.hl S.four S.cap (by omega) h (by omega))
  have := S.tally
  refine ⟨?_,by omega,by omega,cr,ln⟩
  by_cases n : (outer F L).card = 5
  · exact Or.inl ⟨n,S.only4432 total n fail⟩
  exact Or.inr (by omega)

end EFL13M33Three.QuadNine
