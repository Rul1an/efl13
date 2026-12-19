module
public import EFL13.M33Three.ReciprocalTwoBatchPlaneBridge
public import EFL13.M33Three.ReciprocalTwoBatchOddFourHoles
@[expose] public section

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4096

def Reads (V : Deck) (rs : List Word) (xs : Word) : Prop :=
  ∀ r ∈ rs, stamp V r ∈ xs

def Codes (V : Deck) (a lengths xs : Word) := Reads V (FourRoute.rows a lengths) xs

theorem readOne {a : Word} {V : Deck} {j : ℕ} {xs : Word}
    (h : (FourRoute.rows a [j]).map (stamp V) = xs) : Codes V a [j] xs := by
  intro r m
  rw [← h]
  exact List.mem_map_of_mem m

theorem joinCodes {a b c x y : Word} {V : Deck}
    (u : Codes V a b x) (v : Codes V a c y) : Codes V a (b ++ c) (x ++ y) := by
  intro r m
  have eq : FourRoute.rows a (b ++ c) = FourRoute.rows a b ++ FourRoute.rows a c := by
    rw [FourRoute.rows,List.flatMap_append,List.filter_append]
    rfl
  rw [eq] at m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (u r) (v r))

def Simul (n : ℕ) (X Y Z : Word) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∃ k < n,
    x.testBit k = true ∧ y.testBit k = true ∧ z.testBit k = true

theorem simBox {n : ℕ} {X Y Z : Word} (ok : box n X Y Z = true) : Simul n X Y Z :=
  fun _ x _ y _ z => boxOK ok x y z

theorem simSquare {n : ℕ} {X Y : Word} (ok : cube n X Y = true) : Simul n X Y Y :=
  fun _ x _ y _ z => cubeOK ok x y z

theorem simRotate {n : ℕ} {X Y Z : Word} (ok : Simul n Z X Y) : Simul n X Y Z := by
  intro x a y b z c
  obtain ⟨k,s,u,v,w⟩ := ok z c x a y b
  exact ⟨k,s,v,w,u⟩

theorem simAppend {n : ℕ} {X W Y Z : Word}
    (u : Simul n X Y Z) (v : Simul n W Y Z) : Simul n (X ++ W) Y Z := by
  intro x m
  exact (List.mem_append.mp m).elim (u x) (v x)

theorem readRect {V : Deck} {a X Y Z : Word} {B C D : List Word}
    (head : headOK a V = true) (b : Reads V B X) (c : Reads V C Y) (d : Reads V D Z)
    (ok : Simul V.length X Y Z) : FourRoute.Last.Rect fits a B C D := by
  intro x i y j z k
  have good := ok _ (b x i) _ (c y j) _ (d z k)
  exact usePlane (b := x) (c := y) (d := z) head good

theorem readTable {V : Deck} {a X Y Z bs cs ds : Word}
    (head : headOK a V = true) (b : Codes V a bs X) (c : Codes V a cs Y)
    (d : Codes V a ds Z) (ok : Simul V.length X Y Z) :
    FourRoute.Table fits a bs cs ds := by
  intro x i y j z k
  have good := ok _ (b x i) _ (c y j) _ (d z k)
  exact usePlane (b := x) (c := y) (d := z) head good

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
