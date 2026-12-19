module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot06.Normalized
public import EFL13.M33Three.TenQuartet33R06P536.Physical
public import EFL13.M33Three.TenQuartet33R06P524.Physical
public import EFL13.M33Three.TenQuartet33R06P56.Physical
public import EFL13.M33Three.TenPivotLeaf06P28

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06Physical04
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot06.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_2) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot06.core) (by decide +kernel)
  apply TenPivotRoot06.normalized
  intro j hj
  simp only [TenPivotRoot06.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact TenQuartet33R06P536.physical
  · exact TenQuartet33R06P524.physical
  · exact TenQuartet33R06P56.physical
  · exact TenPivotLeaf06P28.physical
end EFL13M33Three.TenPivotRoot06Physical04
