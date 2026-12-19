module
public import EFL13.M33Three.QuadNinePair18Ready
public import EFL13.M33Three.QuadNinePair11Ready
public import EFL13.M33Three.QuadNinePair07Ready
public import EFL13.M33Three.QuadNinePair10Ready
public import EFL13.M33Three.QuadNinePair15Ready
public import EFL13.M33Three.QuadNinePair13Ready
public import EFL13.M33Three.QuadNinePair06Ready
public import EFL13.M33Three.QuadNinePair17Ready
public import EFL13.M33Three.QuadNinePair09Ready
public import EFL13.M33Three.QuadNinePair04Ready
public import EFL13.M33Three.QuadNinePair14Ready
public import EFL13.M33Three.QuadNinePair08Ready
public import EFL13.M33Three.QuadNinePair16Ready
public import EFL13.M33Three.QuadNinePair00Ready
public import EFL13.M33Three.QuadNinePair02Ready
public import EFL13.M33Three.QuadNinePair01Ready
public import EFL13.M33Three.QuadNinePair03Ready
public import EFL13.M33Three.QuadNinePair05Ready
public import EFL13.M33Three.QuadNineMarkClose
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
theorem pairCover : CoversRemaining := by
  intro t g ne
  simp only [lev5,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Stripe3.Z500.pair4432
  · exact Stripe3.Z501.pair4432
  · exact Stripe3.Z502.pair4432
  · exact Stripe3.Pair03.pair4432
  · exact Stripe3.Pair04.pair4432
  · exact Stripe3.Pair05.pair4432
  · exact Stripe3.Pair06.pair4432
  · exact Stripe3.Pair07.pair4432
  · exact Stripe3.Pair08.pair4432
  · exact Stripe3.Pair09.pair4432
  · exact Stripe3.Pair10.pair4432
  · exact Stripe3.Pair11.pair4432
  · exact (ne rfl).elim
  · exact Stripe3.Pair13.pair4432
  · exact Stripe3.Pair14.pair4432
  · exact Stripe3.Pair15.pair4432
  · exact Stripe3.Pair16.pair4432
  · exact Stripe3.Pair17.pair4432
  · exact Stripe3.Pair18.pair4432

variable {F : Family} {L : Line}
theorem Quad.fiveAtEighteen (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) : Colorable F := S.fiveViaPair total n pairCover

theorem Quad.sixOrSeven (S : Quad F L) (total : count F 3 = 18)
    (fail : ¬Colorable F) : (outer F L).card = 6 ∨ (outer F L).card = 7 := by
  rcases (S.window18 total fail).1 with ⟨five,_⟩|h
  · exact (fail (S.fiveAtEighteen total five)).elim
  exact h
end EFL13M33Three.QuadNine
