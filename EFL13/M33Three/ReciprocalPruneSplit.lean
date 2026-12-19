module
public import EFL13.M33Three.ReciprocalPrune
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10

theorem flipFirst {a : Card10} {Y Z : List Card10}
    (test : Cover (Y.drop 0) [a] Z) : Cover [a] Y Z := by
  rw [List.drop_zero] at test
  intro x hx b hb c hc
  exact Batch.swap12 (test b hb x hx c hc)

end EFL13M33Three.QuadNine.Walk10
