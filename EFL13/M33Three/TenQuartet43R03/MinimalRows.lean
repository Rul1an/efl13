module
public import EFL13.M33Three.TenQuartet43R03.Min000_001
public import EFL13.M33Three.TenQuartet43R03.Min000_020
public import EFL13.M33Three.TenQuartet43R03.Min000_034
public import EFL13.M33Three.TenQuartet43R03.Min000_048
public import EFL13.M33Three.TenQuartet43R03.Min000_065
public import EFL13.M33Three.TenQuartet43R03.Min000_083
public import EFL13.M33Three.TenQuartet43R03.Min000_095
public import EFL13.M33Three.TenQuartet43R03.Min000_110
public import EFL13.M33Three.TenQuartet43R03.Min016_017
public import EFL13.M33Three.TenQuartet43R03.Min016_036
public import EFL13.M33Three.TenQuartet43R03.Min016_049
public import EFL13.M33Three.TenQuartet43R03.Min016_065
public import EFL13.M33Three.TenQuartet43R03.Min016_084
public import EFL13.M33Three.TenQuartet43R03.Min016_096
public import EFL13.M33Three.TenQuartet43R03.Min016_110
public import EFL13.M33Three.TenQuartet43R03.Min016_121
public import EFL13.M33Three.TenQuartet43R03.Min032_033
public import EFL13.M33Three.TenQuartet43R03.Min032_064
public import EFL13.M33Three.TenQuartet43R03.Min032_098
public import EFL13.M33Three.TenQuartet43R03.Min032_114
public import EFL13.M33Three.TenQuartet43R03.Min040_041
public import EFL13.M33Three.TenQuartet43R03.Min040_068
public import EFL13.M33Three.TenQuartet43R03.Min040_084
public import EFL13.M33Three.TenQuartet43R03.Min040_104
public import EFL13.M33Three.TenQuartet43R03.Min040_118
public import EFL13.M33Three.TenQuartet43R03.Min048_049
public import EFL13.M33Three.TenQuartet43R03.Min048_076
public import EFL13.M33Three.TenQuartet43R03.Min048_093
public import EFL13.M33Three.TenQuartet43R03.Min048_110
public import EFL13.M33Three.TenQuartet43R03.Min056_057
public import EFL13.M33Three.TenQuartet43R03.Min056_088
public import EFL13.M33Three.TenQuartet43R03.Min056_108
public import EFL13.M33Three.TenQuartet43R03.Min064_065
public import EFL13.M33Three.TenQuartet43R03.Min064_083
public import EFL13.M33Three.TenQuartet43R03.Min064_104
public import EFL13.M33Three.TenQuartet43R03.Min064_118
public import EFL13.M33Three.TenQuartet43R03.Min072_073
public import EFL13.M33Three.TenQuartet43R03.Min072_093
public import EFL13.M33Three.TenQuartet43R03.Min072_112
public import EFL13.M33Three.TenQuartet43R03.Min080_081
public import EFL13.M33Three.TenQuartet43R03.Min080_100
public import EFL13.M33Three.TenQuartet43R03.Min080_116
public import EFL13.M33Three.TenQuartet43R03.Min088_089
public import EFL13.M33Three.TenQuartet43R03.Min088_113
public import EFL13.M33Three.TenQuartet43R03.Min092_093
public import EFL13.M33Three.TenQuartet43R03.Min092_115
public import EFL13.M33Three.TenQuartet43R03.Min096_097
public import EFL13.M33Three.TenQuartet43R03.Min096_118
public import EFL13.M33Three.TenQuartet43R03.Min100_101
public import EFL13.M33Three.TenQuartet43R03.Min104_105
public import EFL13.M33Three.TenQuartet43R03.Min108_109
public import EFL13.M33Three.TenQuartet43R03.Min112_113
public import EFL13.M33Three.TenQuartet43R03.Min114_115
public import EFL13.M33Three.TenQuartet43R03.Min116_117
public import EFL13.M33Three.TenQuartet43R03.Min118_119
public import EFL13.M33Three.TenQuartet43R03.Min120_121
public import EFL13.M33Three.TenQuartet43R03.Min121_122
public import EFL13.M33Three.TenQuartet43R03.CheckedLanes
public import EFL13.M33Three.TenQuartet43R03.Actions

@[expose] public section
namespace EFL13M33Three.TenQuartet43R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem doneAll (i : Fin xs.size) : Done xs.size 8 7 matrix strips ops i := by
  change Fin 122 at i
  fin_cases i
  · exact Or.inr (glue min0_1 (glue min0_20 (glue min0_34 (glue min0_48 (glue min0_65 (glue min0_83 (glue min0_95 min0_110)))))))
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
  · exact Or.inr (glue min16_17 (glue min16_36 (glue min16_49 (glue min16_65 (glue min16_84 (glue min16_96 (glue min16_110 min16_121)))))))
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
  · exact Or.inr (glue min32_33 (glue min32_64 (glue min32_98 min32_114)))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min40_41 (glue min40_68 (glue min40_84 (glue min40_104 min40_118))))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min48_49 (glue min48_76 (glue min48_93 min48_110)))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min56_57 (glue min56_88 min56_108))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min64_65 (glue min64_83 (glue min64_104 min64_118)))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min72_73 (glue min72_93 min72_112))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min80_81 (glue min80_100 min80_116))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min88_89 min88_113)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min92_93 min92_115)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (glue min96_97 min96_118)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min100_101
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min104_105
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min108_109
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min112_113
  · exact skipped (by decide +kernel)
  · exact Or.inr min114_115
  · exact skipped (by decide +kernel)
  · exact Or.inr min116_117
  · exact skipped (by decide +kernel)
  · exact Or.inr min118_119
  · exact skipped (by decide +kernel)
  · exact Or.inr min120_121
  · exact Or.inr min121_122
end EFL13M33Three.TenQuartet43R03
