module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot00.Normalized
public import EFL13.M33Three.TenSplit00P552.Physical
public import EFL13.M33Three.TenCompact00P548
public import EFL13.M33Three.TenCompact00P672
public import EFL13.M33Three.TenDomainReuse00P2592
public import EFL13.M33Three.TenCompact00P44
public import EFL13.M33Three.TenCompact00P168
public import EFL13.M33Three.TenDomainReuse00P524
public import EFL13.M33Three.TenQuartet33R00P2568.Physical
public import EFL13.M33Three.TenPivotLeaf00P56
public import EFL13.M33Three.TenPivotLeaf00P164

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00Physical10
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := []
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot00.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_6) (_rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot00.core) (by decide +kernel)
  apply TenPivotRoot00.normalized
  intro j hj
  simp only [TenPivotRoot00.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSplit00P552.physical
  · exact TenCompact00P548.physical
  · exact TenCompact00P672.physical
  · exact TenDomainReuse00P2592.physical
  · exact TenCompact00P44.physical
  · exact TenCompact00P168.physical
  · exact TenDomainReuse00P524.physical
  · exact TenQuartet33R00P2568.physical
  · exact TenPivotLeaf00P56.physical
  · exact TenPivotLeaf00P164.physical
end EFL13M33Three.TenPivotRoot00Physical10
