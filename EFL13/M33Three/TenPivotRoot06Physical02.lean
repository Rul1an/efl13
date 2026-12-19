module
public import EFL13.M33Three.TenPivotPhysical
public import EFL13.M33Three.TenPivotRoot06.Normalized
public import EFL13.M33Three.TenQuartet33R06P56.Physical
public import EFL13.M33Three.TenPivotLeaf06P28

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06Physical02
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth TenPivot
def leftOver : List (Nat × List Nat) := [(536,[44, 52, 76, 84, 100, 104, 112, 140, 148, 164, 168, 176, 196, 200, 208, 224, 268, 276, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 548, 580, 608, 644, 672, 704, 772, 800, 832, 896, 1036, 1044, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4480, 5124, 5128, 5136, 5152, 5184, 5248, 5376]),
(524,[52, 56, 84, 88, 100, 104, 112, 148, 152, 164, 168, 176, 196, 200, 208, 224, 276, 280, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 5124, 5128, 5136, 5152, 5184, 5248, 5376])]
def Remaining := ∀ j ∈ leftOver, Sol 4 (insert (line j.1) (decoded TenPivotRoot06.core)) (decoded j.2)
theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    (frame : Frame Q a b s3_2_2) (rest : Remaining) : Colorable Q := by
  apply five_physical lin t sz cap h sum frame (core:=TenPivotRoot06.core) (by decide +kernel)
  apply TenPivotRoot06.normalized
  intro j hj
  simp only [TenPivotRoot06.positive,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact rest (536,[44, 52, 76, 84, 100, 104, 112, 140, 148, 164, 168, 176, 196, 200, 208, 224, 268, 276, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 548, 580, 608, 644, 672, 704, 772, 800, 832, 896, 1036, 1044, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4480, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) (by decide +kernel)
  · exact rest (524,[52, 56, 84, 88, 100, 104, 112, 148, 152, 164, 168, 176, 196, 200, 208, 224, 276, 280, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) (by decide +kernel)
  · exact TenQuartet33R06P56.physical
  · exact TenPivotLeaf06P28.physical
end EFL13M33Three.TenPivotRoot06Physical02
