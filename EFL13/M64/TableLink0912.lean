module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0912_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0912
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row912 : TableAt 912 :=
  ⟨EFL64Table.anchors912, EFL64Table.rows912, by decide +kernel, EFL64Table.valid912⟩
private theorem row913 : TableAt 913 :=
  ⟨EFL64Table.anchors913, EFL64Table.rows913, by decide +kernel, EFL64Table.valid913⟩
private theorem row914 : TableAt 914 :=
  ⟨EFL64Table.anchors914, EFL64Table.rows914, by decide +kernel, EFL64Table.valid914⟩
private theorem row915 : TableAt 915 :=
  ⟨EFL64Table.anchors915, EFL64Table.rows915, by decide +kernel, EFL64Table.valid915⟩
private theorem row916 : TableAt 916 :=
  ⟨EFL64Table.anchors916, EFL64Table.rows916, by decide +kernel, EFL64Table.valid916⟩
private theorem row917 : TableAt 917 :=
  ⟨EFL64Table.anchors917, EFL64Table.rows917, by decide +kernel, EFL64Table.valid917⟩
private theorem row918 : TableAt 918 :=
  ⟨EFL64Table.anchors918, EFL64Table.rows918, by decide +kernel, EFL64Table.valid918⟩
private theorem row919 : TableAt 919 :=
  ⟨EFL64Table.anchors919, EFL64Table.rows919, by decide +kernel, EFL64Table.valid919⟩
private theorem row920 : TableAt 920 :=
  ⟨EFL64Table.anchors920, EFL64Table.rows920, by decide +kernel, EFL64Table.valid920⟩
private theorem row921 : TableAt 921 :=
  ⟨EFL64Table.anchors921, EFL64Table.rows921, by decide +kernel, EFL64Table.valid921⟩
private theorem row922 : TableAt 922 :=
  ⟨EFL64Table.anchors922, EFL64Table.rows922, by decide +kernel, EFL64Table.valid922⟩
private theorem row923 : TableAt 923 :=
  ⟨EFL64Table.anchors923, EFL64Table.rows923, by decide +kernel, EFL64Table.valid923⟩

theorem covered : CoversRange TableAt 912 924 := by
  refine fromOffset (Goal := TableAt) (lo := 912) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row912
  · exact row913
  · exact row914
  · exact row915
  · exact row916
  · exact row917
  · exact row918
  · exact row919
  · exact row920
  · exact row921
  · exact row922
  · exact row923

end EFL64Assembly.TableLink0912
