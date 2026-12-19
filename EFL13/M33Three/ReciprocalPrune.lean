module
public import EFL13.M33Three.ReciprocalWide
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10

def avoidFirst (a : Card10) (Y : List Card10) :=
  Y.filter (fun b => a.1 &&& b.1 == 0)

theorem pruneFirst {a : Card10} {X Y Z : List Card10}
    (test : Cover [a] (avoidFirst a Y) (avoidFirst a Z))
    (rest : Cover X Y Z) : Cover (a :: X) Y Z := by
  intro x hx b hb c hc xb xc bc
  rcases List.mem_cons.mp hx with rfl | m
  · exact test x (by simp) b (List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr xb⟩)
      c (List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr xc⟩) xb xc bc
  · exact rest x m b hb c hc xb xc bc

theorem lastFirst (Y Z : List Card10) : Cover [] Y Z := by
  intro a ha
  exact False.elim (List.not_mem_nil ha)

theorem oneFirst {a : Card10} {Y Z : List Card10} {h d n : ℕ}
    (test : Batch.screen true h d n [a] (avoidFirst a Y) (avoidFirst a Z) = true) :
    Cover [a] (avoidFirst a Y) (avoidFirst a Z) :=
  Batch.screenOK test


end EFL13M33Three.QuadNine.Walk10
