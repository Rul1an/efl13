module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0936_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0936
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row936 : TableAt 936 :=
  ⟨EFL64Table.anchors936, EFL64Table.rows936, by decide +kernel, EFL64Table.valid936⟩
private theorem row937 : TableAt 937 :=
  ⟨EFL64Table.anchors937, EFL64Table.rows937, by decide +kernel, EFL64Table.valid937⟩
private theorem row938 : TableAt 938 :=
  ⟨EFL64Table.anchors938, EFL64Table.rows938, by decide +kernel, EFL64Table.valid938⟩
private theorem row939 : TableAt 939 :=
  ⟨EFL64Table.anchors939, EFL64Table.rows939, by decide +kernel, EFL64Table.valid939⟩
private theorem row940 : TableAt 940 :=
  ⟨EFL64Table.anchors940, EFL64Table.rows940, by decide +kernel, EFL64Table.valid940⟩
private theorem row941 : TableAt 941 :=
  ⟨EFL64Table.anchors941, EFL64Table.rows941, by decide +kernel, EFL64Table.valid941⟩
private theorem row942 : TableAt 942 :=
  ⟨EFL64Table.anchors942, EFL64Table.rows942, by decide +kernel, EFL64Table.valid942⟩
private theorem row943 : TableAt 943 :=
  ⟨EFL64Table.anchors943, EFL64Table.rows943, by decide +kernel, EFL64Table.valid943⟩
private theorem row944 : TableAt 944 :=
  ⟨EFL64Table.anchors944, EFL64Table.rows944, by decide +kernel, EFL64Table.valid944⟩
private theorem row945 : TableAt 945 :=
  ⟨EFL64Table.anchors945, EFL64Table.rows945, by decide +kernel, EFL64Table.valid945⟩
private theorem row946 : TableAt 946 :=
  ⟨EFL64Table.anchors946, EFL64Table.rows946, by decide +kernel, EFL64Table.valid946⟩
private theorem row947 : TableAt 947 :=
  ⟨EFL64Table.anchors947, EFL64Table.rows947, by decide +kernel, EFL64Table.valid947⟩

theorem covered : CoversRange TableAt 936 948 := by
  refine fromOffset (Goal := TableAt) (lo := 936) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row936
  · exact row937
  · exact row938
  · exact row939
  · exact row940
  · exact row941
  · exact row942
  · exact row943
  · exact row944
  · exact row945
  · exact row946
  · exact row947

end EFL64Assembly.TableLink0936
