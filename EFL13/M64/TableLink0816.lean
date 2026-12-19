module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0816_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0816
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row816 : TableAt 816 :=
  ⟨EFL64Table.anchors816, EFL64Table.rows816, by decide +kernel, EFL64Table.valid816⟩
private theorem row817 : TableAt 817 :=
  ⟨EFL64Table.anchors817, EFL64Table.rows817, by decide +kernel, EFL64Table.valid817⟩
private theorem row818 : TableAt 818 :=
  ⟨EFL64Table.anchors818, EFL64Table.rows818, by decide +kernel, EFL64Table.valid818⟩
private theorem row819 : TableAt 819 :=
  ⟨EFL64Table.anchors819, EFL64Table.rows819, by decide +kernel, EFL64Table.valid819⟩
private theorem row820 : TableAt 820 :=
  ⟨EFL64Table.anchors820, EFL64Table.rows820, by decide +kernel, EFL64Table.valid820⟩
private theorem row821 : TableAt 821 :=
  ⟨EFL64Table.anchors821, EFL64Table.rows821, by decide +kernel, EFL64Table.valid821⟩
private theorem row822 : TableAt 822 :=
  ⟨EFL64Table.anchors822, EFL64Table.rows822, by decide +kernel, EFL64Table.valid822⟩
private theorem row823 : TableAt 823 :=
  ⟨EFL64Table.anchors823, EFL64Table.rows823, by decide +kernel, EFL64Table.valid823⟩
private theorem row824 : TableAt 824 :=
  ⟨EFL64Table.anchors824, EFL64Table.rows824, by decide +kernel, EFL64Table.valid824⟩
private theorem row825 : TableAt 825 :=
  ⟨EFL64Table.anchors825, EFL64Table.rows825, by decide +kernel, EFL64Table.valid825⟩
private theorem row826 : TableAt 826 :=
  ⟨EFL64Table.anchors826, EFL64Table.rows826, by decide +kernel, EFL64Table.valid826⟩
private theorem row827 : TableAt 827 :=
  ⟨EFL64Table.anchors827, EFL64Table.rows827, by decide +kernel, EFL64Table.valid827⟩

theorem covered : CoversRange TableAt 816 828 := by
  refine fromOffset (Goal := TableAt) (lo := 816) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row816
  · exact row817
  · exact row818
  · exact row819
  · exact row820
  · exact row821
  · exact row822
  · exact row823
  · exact row824
  · exact row825
  · exact row826
  · exact row827

end EFL64Assembly.TableLink0816
