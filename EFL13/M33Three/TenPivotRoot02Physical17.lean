module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot02.Normalized
public import EFL13.M33Three.TenSplit02P152.Physical
public import EFL13.M33Three.TenSplit02P280.Physical
public import EFL13.M33Three.TenDomainReuse02P536
public import EFL13.M33Three.TenCompact02P140
public import EFL13.M33Three.TenCompact02P268
public import EFL13.M33Three.TenDomainReuse02P524
public import EFL13.M33Three.TenCompact02P648
public import EFL13.M33Three.TenCompact02P1288
public import EFL13.M33Three.TenCompact02P1544
public import EFL13.M33Three.TenDomainReuse02P2568
public import EFL13.M33Three.TenCompact02P28
public import EFL13.M33Three.TenCompact02P56
public import EFL13.M33Three.TenQuartet33R02P1160.Physical
public import EFL13.M33Three.TenPivotLeaf02P2312
public import EFL13.M33Three.TenPivotLeaf02P4616
public import EFL13.M33Three.TenPivotLeaf02P1540
public import EFL13.M33Three.TenPivotLeaf02P2688

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02Physical17
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot02.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_4) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot02.core) (by decide +kernel)
  apply TenPivotRoot02.normalized
  intro j hj
  simp only [TenPivotRoot02.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSplit02P152.physical
  · exact TenSplit02P280.physical
  · exact TenDomainReuse02P536.physical
  · exact TenCompact02P140.physical
  · exact TenCompact02P268.physical
  · exact TenDomainReuse02P524.physical
  · exact TenCompact02P648.physical
  · exact TenCompact02P1288.physical
  · exact TenCompact02P1544.physical
  · exact TenDomainReuse02P2568.physical
  · exact TenCompact02P28.physical
  · exact TenCompact02P56.physical
  · exact TenQuartet33R02P1160.physical
  · exact TenPivotLeaf02P2312.physical
  · exact TenPivotLeaf02P4616.physical
  · exact TenPivotLeaf02P1540.physical
  · exact TenPivotLeaf02P2688.physical
end EFL13M33Three.TenPivotRoot02Physical17
