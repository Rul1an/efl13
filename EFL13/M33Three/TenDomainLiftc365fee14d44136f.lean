module
public import EFL13.M33Three.TenBookStep32cc547ef7Toc365fee14d
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainLiftc365fee14d44136f
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot Triangle
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Needed : Prop where
theorem lift (_b : Needed) : TenQuartetTransferc365fee14d.Books := by
  constructor
theorem advance {P : Prop} (previous : TenQuartetTransfer32cc547ef7.Books → P) (b : Needed) : P :=
  TenBookStep32cc547ef7Toc365fee14d.advance previous (lift b)
end EFL13M33Three.TenDomainLiftc365fee14d44136f
