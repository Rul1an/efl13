module
public import EFL13.M33Three.Pivot
@[expose] public section
namespace EFL13M33Stars.Anchor4
def anchors : List Nat := [4152, 4544, 7680]
def pivot : Nat := 12
def roots : List (List Nat) := [[4152, 4544, 7680, 4097, 4098, 4100], [4152, 4544, 7680, 4102, 4097]]
def witnesses : List (Nat × Nat) := [(0,3582863703552528), (1,3582863703552528), (1,3582863703552513), (1,3582863703552033)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : validate (accepts anchors pivot roots) (enumerate (legalEdges anchors pivot)) witnesses = true := by
  decide +kernel
theorem complete (chosen : Nat → Bool)
    (disj : ((legalEdges anchors pivot).filter chosen).Pairwise (fun a b => a &&& b = 0)) :
    ∃ w, accepts anchors pivot roots ((legalEdges anchors pivot).filter chosen) w = true :=
  covers_star _ _ _ _ checked chosen disj
end EFL13M33Stars.Anchor4
