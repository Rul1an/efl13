module
public import EFL13.M33Three.TenQuartet43R03.MinimalRows
public import EFL13.M33Three.QuartetReindex
public import EFL13.M33Three.TenLinkedFourRoute

@[expose] public section
namespace EFL13M33Three.TenQuartet43R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem colour : FamilySol 4 core := Restricted.reindexed coverage (Restricted.solve_domain xs plans matrix strips 8 7 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll)
open EFL13Completion Outside TenLinkedGrowth
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=7)
    (frame : Frame Q a b s4_2_7) : Colorable Q :=
  four_book_physical lin t sz cap h sum frame (core:=core) (by decide +kernel) colour
end EFL13M33Three.TenQuartet43R03
