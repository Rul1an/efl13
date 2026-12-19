module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot05.Normalized
public import EFL13.M33Three.TenSplit05P28.Physical
public import EFL13.M33Three.TenCompact05P56
public import EFL13.M33Three.TenCompact05P280
public import EFL13.M33Three.TenCompact05P536
public import EFL13.M33Three.TenCompact05P1048
public import EFL13.M33Three.TenCompact05P2072
public import EFL13.M33Three.TenDomainReuse05P4120
public import EFL13.M33Three.TenCompact05P268
public import EFL13.M33Three.TenCompact05P524
public import EFL13.M33Three.TenCompact05P1036
public import EFL13.M33Three.TenCompact05P1288
public import EFL13.M33Three.TenCompact05P2060
public import EFL13.M33Three.TenCompact05P2312
public import EFL13.M33Three.TenQuartet33R05P2568.Physical
public import EFL13.M33Three.TenPivotLeaf05P4108
public import EFL13.M33Three.TenPivotLeaf05P4360

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05Physical16
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot05.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_1) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot05.core) (by decide +kernel)
  apply TenPivotRoot05.normalized
  intro j hj
  simp only [TenPivotRoot05.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSplit05P28.physical
  · exact TenCompact05P56.physical
  · exact TenCompact05P280.physical
  · exact TenCompact05P536.physical
  · exact TenCompact05P1048.physical
  · exact TenCompact05P2072.physical
  · exact TenDomainReuse05P4120.physical
  · exact TenCompact05P268.physical
  · exact TenCompact05P524.physical
  · exact TenCompact05P1036.physical
  · exact TenCompact05P1288.physical
  · exact TenCompact05P2060.physical
  · exact TenCompact05P2312.physical
  · exact TenQuartet33R05P2568.physical
  · exact TenPivotLeaf05P4108.physical
  · exact TenPivotLeaf05P4360.physical
end EFL13M33Three.TenPivotRoot05Physical16
