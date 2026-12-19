module
public import EFL13.M33Three.TenQuartet43R08.Min000_001
public import EFL13.M33Three.TenQuartet43R08.Min000_069
public import EFL13.M33Three.TenQuartet43R08.Min003_004
public import EFL13.M33Three.TenQuartet43R08.Min003_071
public import EFL13.M33Three.TenQuartet43R08.Min005_006
public import EFL13.M33Three.TenQuartet43R08.Min005_045
public import EFL13.M33Three.TenQuartet43R08.Min005_074
public import EFL13.M33Three.TenQuartet43R08.Min005_093
public import EFL13.M33Three.TenQuartet43R08.Min030_031
public import EFL13.M33Three.TenQuartet43R08.Min030_046
public import EFL13.M33Three.TenQuartet43R08.Min030_069
public import EFL13.M33Three.TenQuartet43R08.Min038_039
public import EFL13.M33Three.TenQuartet43R08.Min040_041
public import EFL13.M33Three.TenQuartet43R08.Min042_043
public import EFL13.M33Three.TenQuartet43R08.Min042_108
public import EFL13.M33Three.TenQuartet43R08.Min044_045
public import EFL13.M33Three.TenQuartet43R08.Min044_098
public import EFL13.M33Three.TenQuartet43R08.Min044_121
public import EFL13.M33Three.TenQuartet43R08.Min061_062
public import EFL13.M33Three.TenQuartet43R08.Min061_090
public import EFL13.M33Three.TenQuartet43R08.Min069_070
public import EFL13.M33Three.TenQuartet43R08.Min120_121
public import EFL13.M33Three.TenQuartet43R08.CheckedLanes
public import EFL13.M33Three.TenQuartet43R08.Actions

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem doneAll (i : Fin xs.size) : Done xs.size 9 7 matrix strips ops i := by
  change Fin 124 at i
  fin_cases i
  · exact Or.inr (glue min0_1 min0_69)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min3_4 min3_71)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min5_6 (glue min5_45 (glue min5_74 min5_93)))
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
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min30_31 (glue min30_46 min30_69))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min38_39
  · exact skipped (by decide +kernel)
  · exact Or.inr min40_41
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min42_43 min42_108)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min44_45 (glue min44_98 min44_121))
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
  · exact Or.inr (glue min61_62 min61_90)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min69_70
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
  · exact Or.inr min120_121
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
end EFL13M33Three.TenQuartet43R08
