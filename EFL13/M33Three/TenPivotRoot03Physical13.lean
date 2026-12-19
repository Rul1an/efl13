module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot03.Normalized
public import EFL13.M33Three.TenSplit03P648.Physical
public import EFL13.M33Three.TenSplit03P1160.Physical
public import EFL13.M33Three.TenCompact03P152
public import EFL13.M33Three.TenCompact03P536
public import EFL13.M33Three.TenCompact03P1048
public import EFL13.M33Three.TenCompact03P140
public import EFL13.M33Three.TenCompact03P524
public import EFL13.M33Three.TenCompact03P1036
public import EFL13.M33Three.TenCompact03P2568
public import EFL13.M33Three.TenQuartet33R03P28.Physical
public import EFL13.M33Three.TenPivotLeaf03P56
public import EFL13.M33Three.TenPivotLeaf03P644
public import EFL13.M33Three.TenPivotLeaf03P1156

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03Physical13
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot03.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_5) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot03.core) (by decide +kernel)
  apply TenPivotRoot03.normalized
  intro j hj
  simp only [TenPivotRoot03.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSplit03P648.physical
  · exact TenSplit03P1160.physical
  · exact TenCompact03P152.physical
  · exact TenCompact03P536.physical
  · exact TenCompact03P1048.physical
  · exact TenCompact03P140.physical
  · exact TenCompact03P524.physical
  · exact TenCompact03P1036.physical
  · exact TenCompact03P2568.physical
  · exact TenQuartet33R03P28.physical
  · exact TenPivotLeaf03P56.physical
  · exact TenPivotLeaf03P644.physical
  · exact TenPivotLeaf03P1156.physical
end EFL13M33Three.TenPivotRoot03Physical13
