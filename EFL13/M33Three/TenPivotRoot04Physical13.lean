module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot04.Normalized
public import EFL13.M33Three.TenDomainReuse04P648
public import EFL13.M33Three.TenDomainReuse04P1160
public import EFL13.M33Three.TenDomainReuse04P152
public import EFL13.M33Three.TenDomainReuse04P536
public import EFL13.M33Three.TenDomainReuse04P1048
public import EFL13.M33Three.TenDomainReuse04P140
public import EFL13.M33Three.TenDomainReuse04P524
public import EFL13.M33Three.TenDomainReuse04P1036
public import EFL13.M33Three.TenDomainReuse04P2568
public import EFL13.M33Three.TenDomainReuse04P28
public import EFL13.M33Three.TenPivotLeaf04P56
public import EFL13.M33Three.TenPivotLeaf04P644
public import EFL13.M33Three.TenPivotLeaf04P1156

@[expose] public section
namespace EFL13M33Three.TenPivotRoot04Physical13
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot04.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_0) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot04.core) (by decide +kernel)
  apply TenPivotRoot04.normalized
  intro j hj
  simp only [TenPivotRoot04.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenDomainReuse04P648.physical
  · exact TenDomainReuse04P1160.physical
  · exact TenDomainReuse04P152.physical
  · exact TenDomainReuse04P536.physical
  · exact TenDomainReuse04P1048.physical
  · exact TenDomainReuse04P140.physical
  · exact TenDomainReuse04P524.physical
  · exact TenDomainReuse04P1036.physical
  · exact TenDomainReuse04P2568.physical
  · exact TenDomainReuse04P28.physical
  · exact TenPivotLeaf04P56.physical
  · exact TenPivotLeaf04P644.physical
  · exact TenPivotLeaf04P1156.physical
end EFL13M33Three.TenPivotRoot04Physical13
