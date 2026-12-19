module
public import EFL13.M33Three.Pivot
@[expose] public section
namespace EFL13M33Stars.Anchor1
def anchors : List Nat := [60, 4544, 7680]
def pivot : Nat := 12
def roots : List (List Nat) := [[60, 4544, 7680, 4097, 4098, 4100, 4104, 4112, 4128], [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128], [60, 4544, 7680, 4130, 4097, 4100, 4104, 4112], [60, 4544, 7680, 4130, 4113, 4100, 4104]]
def witnesses : List (Nat × Nat) := [(0,3582863703552528), (2,3582863703552528), (2,3582863702569488), (2,3582863702446608), (2,3582863702435088), (2,3582863703552513), (3,3582863702569488), (3,3582863702446608), (3,3582863702435088), (2,3582863702569473), (3,3582863703552528), (3,3582863701463568), (3,3582863701452048), (2,3582863702446593), (3,3582863703491088), (3,3582863701525008), (3,3582863701329168), (2,3582863702435073), (3,3582863703483408), (3,3582863701517328), (3,3582863701333008), (1,3582863703552528)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : validate (accepts anchors pivot roots) (enumerate (legalEdges anchors pivot)) witnesses = true := by
  decide +kernel
theorem complete (chosen : Nat → Bool)
    (disj : ((legalEdges anchors pivot).filter chosen).Pairwise (fun a b => a &&& b = 0)) :
    ∃ w, accepts anchors pivot roots ((legalEdges anchors pivot).filter chosen) w = true :=
  covers_star _ _ _ _ checked chosen disj
end EFL13M33Stars.Anchor1
