module
public import EFL13.M33Three.TenQuartet33R06P536.Min000_001
public import EFL13.M33Three.TenQuartet33R06P536.Min000_036
public import EFL13.M33Three.TenQuartet33R06P536.Min000_061
public import EFL13.M33Three.TenQuartet33R06P536.Min000_079
public import EFL13.M33Three.TenQuartet33R06P536.Min000_097
public import EFL13.M33Three.TenQuartet33R06P536.Min004_005
public import EFL13.M33Three.TenQuartet33R06P536.Min004_043
public import EFL13.M33Three.TenQuartet33R06P536.Min004_080
public import EFL13.M33Three.TenQuartet33R06P536.Min005_006
public import EFL13.M33Three.TenQuartet33R06P536.Min005_056
public import EFL13.M33Three.TenQuartet33R06P536.Min005_080
public import EFL13.M33Three.TenQuartet33R06P536.Min006_007
public import EFL13.M33Three.TenQuartet33R06P536.Min006_060
public import EFL13.M33Three.TenQuartet33R06P536.Min006_091
public import EFL13.M33Three.TenQuartet33R06P536.Min014_015
public import EFL13.M33Three.TenQuartet33R06P536.Min014_042
public import EFL13.M33Three.TenQuartet33R06P536.Min014_084
public import EFL13.M33Three.TenQuartet33R06P536.Min014_108
public import EFL13.M33Three.TenQuartet33R06P536.Min017_018
public import EFL13.M33Three.TenQuartet33R06P536.Min017_046
public import EFL13.M33Three.TenQuartet33R06P536.Min017_093
public import EFL13.M33Three.TenQuartet33R06P536.Min018_019
public import EFL13.M33Three.TenQuartet33R06P536.Min018_048
public import EFL13.M33Three.TenQuartet33R06P536.Min018_095
public import EFL13.M33Three.TenQuartet33R06P536.Min019_020
public import EFL13.M33Three.TenQuartet33R06P536.Min019_056
public import EFL13.M33Three.TenQuartet33R06P536.Min019_096
public import EFL13.M33Three.TenQuartet33R06P536.Min020_021
public import EFL13.M33Three.TenQuartet33R06P536.Min020_076
public import EFL13.M33Three.TenQuartet33R06P536.Min020_097
public import EFL13.M33Three.TenQuartet33R06P536.Min036_037
public import EFL13.M33Three.TenQuartet33R06P536.Min036_080
public import EFL13.M33Three.TenQuartet33R06P536.Min037_038
public import EFL13.M33Three.TenQuartet33R06P536.Min037_091
public import EFL13.M33Three.TenQuartet33R06P536.Min038_039
public import EFL13.M33Three.TenQuartet33R06P536.Min038_068
public import EFL13.M33Three.TenQuartet33R06P536.Min038_086
public import EFL13.M33Three.TenQuartet33R06P536.Min041_042
public import EFL13.M33Three.TenQuartet33R06P536.Min041_078
public import EFL13.M33Three.TenQuartet33R06P536.Min041_102
public import EFL13.M33Three.TenQuartet33R06P536.Min042_043
public import EFL13.M33Three.TenQuartet33R06P536.Min042_081
public import EFL13.M33Three.TenQuartet33R06P536.Min043_044
public import EFL13.M33Three.TenQuartet33R06P536.Min043_095
public import EFL13.M33Three.TenQuartet33R06P536.Min056_057
public import EFL13.M33Three.TenQuartet33R06P536.Min076_077
public import EFL13.M33Three.TenQuartet33R06P536.Min078_079
public import EFL13.M33Three.TenQuartet33R06P536.Min078_109
public import EFL13.M33Three.TenQuartet33R06P536.Min079_080
public import EFL13.M33Three.TenQuartet33R06P536.Min080_081
public import EFL13.M33Three.TenQuartet33R06P536.Min081_082
public import EFL13.M33Three.TenQuartet33R06P536.Min091_092
public import EFL13.M33Three.TenQuartet33R06P536.Min092_093
public import EFL13.M33Three.TenQuartet33R06P536.CheckedLanes
public import EFL13.M33Three.TenQuartet33R06P536.Actions

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem doneAll (i : Fin xs.size) : Done xs.size 9 7 matrix strips ops i := by
  change Fin 112 at i
  fin_cases i
  · exact Or.inr (glue min0_1 (glue min0_36 (glue min0_61 (glue min0_79 min0_97))))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min4_5 (glue min4_43 min4_80))
  · exact Or.inr (glue min5_6 (glue min5_56 min5_80))
  · exact Or.inr (glue min6_7 (glue min6_60 min6_91))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min14_15 (glue min14_42 (glue min14_84 min14_108)))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min17_18 (glue min17_46 min17_93))
  · exact Or.inr (glue min18_19 (glue min18_48 min18_95))
  · exact Or.inr (glue min19_20 (glue min19_56 min19_96))
  · exact Or.inr (glue min20_21 (glue min20_76 min20_97))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min36_37 min36_80)
  · exact Or.inr (glue min37_38 min37_91)
  · exact Or.inr (glue min38_39 (glue min38_68 min38_86))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min41_42 (glue min41_78 min41_102))
  · exact Or.inr (glue min42_43 min42_81)
  · exact Or.inr (glue min43_44 min43_95)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min56_57
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min76_77
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min78_79 min78_109)
  · exact Or.inr min79_80
  · exact Or.inr min80_81
  · exact Or.inr min81_82
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min91_92
  · exact Or.inr min92_93
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
