module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot01.Normalized
public import EFL13.M33Three.TenSplit01P328.Physical
public import EFL13.M33Three.TenSplit01P76.Physical
public import EFL13.M33Three.TenSplit01P88.Physical
public import EFL13.M33Three.TenDomainReuse01P268
public import EFL13.M33Three.TenDomainReuse01P280
public import EFL13.M33Three.TenCompact01P1096
public import EFL13.M33Three.TenCompact01P1288
public import EFL13.M33Three.TenCompact01P2120
public import EFL13.M33Three.TenCompact01P2312
public import EFL13.M33Three.TenCompact01P4168
public import EFL13.M33Three.TenDomainReuse01P4360
public import EFL13.M33Three.TenCompact01P324
public import EFL13.M33Three.TenCompact01P1344
public import EFL13.M33Three.TenCompact01P2368
public import EFL13.M33Three.TenDomainReuse01P4416
public import EFL13.M33Three.TenCompact01P28
public import EFL13.M33Three.TenCompact01P1036
public import EFL13.M33Three.TenCompact01P1048
public import EFL13.M33Three.TenQuartet33R01P2060.Physical
public import EFL13.M33Three.TenQuartet33R01P2072.Physical
public import EFL13.M33Three.TenPivotLeaf01P4108
public import EFL13.M33Three.TenPivotLeaf01P4120
public import EFL13.M33Three.TenPivotLeaf01P5128
public import EFL13.M33Three.TenPivotLeaf01P1092
public import EFL13.M33Three.TenPivotLeaf01P1284

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01Physical25
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot01.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_3) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot01.core) (by decide +kernel)
  apply TenPivotRoot01.normalized
  intro j hj
  simp only [TenPivotRoot01.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSplit01P328.physical
  · exact TenSplit01P76.physical
  · exact TenSplit01P88.physical
  · exact TenDomainReuse01P268.physical
  · exact TenDomainReuse01P280.physical
  · exact TenCompact01P1096.physical
  · exact TenCompact01P1288.physical
  · exact TenCompact01P2120.physical
  · exact TenCompact01P2312.physical
  · exact TenCompact01P4168.physical
  · exact TenDomainReuse01P4360.physical
  · exact TenCompact01P324.physical
  · exact TenCompact01P1344.physical
  · exact TenCompact01P2368.physical
  · exact TenDomainReuse01P4416.physical
  · exact TenCompact01P28.physical
  · exact TenCompact01P1036.physical
  · exact TenCompact01P1048.physical
  · exact TenQuartet33R01P2060.physical
  · exact TenQuartet33R01P2072.physical
  · exact TenPivotLeaf01P4108.physical
  · exact TenPivotLeaf01P4120.physical
  · exact TenPivotLeaf01P5128.physical
  · exact TenPivotLeaf01P1092.physical
  · exact TenPivotLeaf01P1284.physical
end EFL13M33Three.TenPivotRoot01Physical25
