module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneCases
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open FourRoute.Last
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def cutX {α : Type} (l : List α) := l.take 220 ++ l.drop 221
def cutY {α : Type} (l : List α) :=
  l.take 402 ++ (l.drop 403).take 9 ++ (l.drop 413).take 18 ++
    (l.drop 432).take 9 ++ l.drop 442

theorem cutXOK : X = cutX (FourRoute.rows head [4]) := by
  apply eq_of_beq
  decide +kernel

theorem cutYOK : FourRoute.Last.rest = cutY (FourRoute.rows head [3]) := by
  apply eq_of_beq
  decide +kernel

theorem sliced {V : Deck} {x y z : Word}
    (h : headOK head V = true)
    (b : (FourRoute.rows head [4]).map (stamp V) = x)
    (c : (FourRoute.rows head [3]).map (stamp V) = y)
    (d : (FourRoute.rows head [0]).map (stamp V) = z)
    (full : box V.length (cutX x) y z = true)
    (part : box V.length [stamp V special] (cutY y) z = true) :
    FourRoute.Table fits head [4] [3] [0] := by
  have bx : Reads V X (cutX x) := by
    have e : X.map (stamp V) = cutX x := by
      rw [cutXOK]
      simp only [cutX,List.map_append,List.map_take,List.map_drop,b]
    intro r m
    rw [← e]
    exact List.mem_map_of_mem m
  have cy : Reads V FourRoute.Last.rest (cutY y) := by
    have e : FourRoute.Last.rest.map (stamp V) = cutY y := by
      rw [cutYOK]
      simp only [cutY,List.map_append,List.map_take,List.map_drop,c]
    intro r m
    rw [← e]
    exact List.mem_map_of_mem m
  have one : Reads V [special] [stamp V special] := by
    intro r m
    rw [List.mem_singleton.mp m]
    exact List.mem_cons_self
  exact FourRoute.Last.join
    (readRect h bx (readOne c) (readOne d) (simBox full))
    (readRect h one cy (readOne d) (simBox part))

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
