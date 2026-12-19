module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0864_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0864
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row864 : TableAt 864 :=
  ⟨EFL64Table.anchors864, EFL64Table.rows864, by decide +kernel, EFL64Table.valid864⟩
private theorem row865 : TableAt 865 :=
  ⟨EFL64Table.anchors865, EFL64Table.rows865, by decide +kernel, EFL64Table.valid865⟩
private theorem row866 : TableAt 866 :=
  ⟨EFL64Table.anchors866, EFL64Table.rows866, by decide +kernel, EFL64Table.valid866⟩
private theorem row867 : TableAt 867 :=
  ⟨EFL64Table.anchors867, EFL64Table.rows867, by decide +kernel, EFL64Table.valid867⟩
private theorem row868 : TableAt 868 :=
  ⟨EFL64Table.anchors868, EFL64Table.rows868, by decide +kernel, EFL64Table.valid868⟩
private theorem row869 : TableAt 869 :=
  ⟨EFL64Table.anchors869, EFL64Table.rows869, by decide +kernel, EFL64Table.valid869⟩
private theorem row870 : TableAt 870 :=
  ⟨EFL64Table.anchors870, EFL64Table.rows870, by decide +kernel, EFL64Table.valid870⟩
private theorem row871 : TableAt 871 :=
  ⟨EFL64Table.anchors871, EFL64Table.rows871, by decide +kernel, EFL64Table.valid871⟩
private theorem row872 : TableAt 872 :=
  ⟨EFL64Table.anchors872, EFL64Table.rows872, by decide +kernel, EFL64Table.valid872⟩
private theorem row873 : TableAt 873 :=
  ⟨EFL64Table.anchors873, EFL64Table.rows873, by decide +kernel, EFL64Table.valid873⟩
private theorem row874 : TableAt 874 :=
  ⟨EFL64Table.anchors874, EFL64Table.rows874, by decide +kernel, EFL64Table.valid874⟩
private theorem row875 : TableAt 875 :=
  ⟨EFL64Table.anchors875, EFL64Table.rows875, by decide +kernel, EFL64Table.valid875⟩

theorem covered : CoversRange TableAt 864 876 := by
  refine fromOffset (Goal := TableAt) (lo := 864) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row864
  · exact row865
  · exact row866
  · exact row867
  · exact row868
  · exact row869
  · exact row870
  · exact row871
  · exact row872
  · exact row873
  · exact row874
  · exact row875

end EFL64Assembly.TableLink0864
