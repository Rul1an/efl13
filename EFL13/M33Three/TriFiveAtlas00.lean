module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock000
public import EFL13.M33Three.TriFiveBlock001
public import EFL13.M33Three.TriFiveBlock002
public import EFL13.M33Three.TriFiveBlock003
public import EFL13.M33Three.TriFiveBlock004
public import EFL13.M33Three.TriFiveBlock005
public import EFL13.M33Three.TriFiveBlock006
public import EFL13.M33Three.TriFiveBlock007
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets0 : Layer := [s8_0,s8_1,s8_2,s8_3,s8_4,s8_5,s8_6,s8_7,s8_8,s8_9,s8_10,s8_11,s8_12,s8_13,s8_14,s8_15,s8_16,s8_17,s8_18,s8_19,s8_20,s8_21,s8_22,s8_23,s8_24,s8_25,s8_26,s8_27,s8_28,s8_29,s8_30,s8_31,s8_32,s8_33,s8_34,s8_35,s8_36,s8_37,s8_38,s8_39,s8_40,s8_41,s8_42,s8_43,s8_44,s8_45,s8_46,s8_47,s8_48,s8_49,s8_50,s8_51,s8_52,s8_53,s8_54,s8_55,s8_56,s8_57,s8_58,s8_59,s8_60,s8_61,s8_62,s8_63,s8_64,s8_65,s8_66,s8_67,s8_68,s8_69,s8_70,s8_71,s8_72,s8_73,s8_74,s8_75,s8_76,s8_77,s8_78,s8_79,s8_80,s8_81,s8_82,s8_83,s8_84,s8_85,s8_86,s8_87,s8_88,s8_89,s8_90,s8_91,s8_92,s8_93,s8_94,s8_95]
theorem covers0 : ∀ s ∈ targets0, Catalogue8 s := by
  intro s h
  simp only [targets0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨10,R0.data,by decide +kernel,by decide +kernel,by decide +kernel,R0.all⟩
  · exact ⟨13,R1.data,by decide +kernel,by decide +kernel,by decide +kernel,R1.all⟩
  · exact ⟨11,R2.data,by decide +kernel,by decide +kernel,by decide +kernel,R2.all⟩
  · exact ⟨9,R3.data,by decide +kernel,by decide +kernel,by decide +kernel,R3.all⟩
  · exact ⟨7,R4.data,by decide +kernel,by decide +kernel,by decide +kernel,R4.all⟩
  · exact ⟨7,R5.data,by decide +kernel,by decide +kernel,by decide +kernel,R5.all⟩
  · exact ⟨13,R6.data,by decide +kernel,by decide +kernel,by decide +kernel,R6.all⟩
  · exact ⟨13,R7.data,by decide +kernel,by decide +kernel,by decide +kernel,R7.all⟩
  · exact ⟨10,R8.data,by decide +kernel,by decide +kernel,by decide +kernel,R8.all⟩
  · exact ⟨15,R9.data,by decide +kernel,by decide +kernel,by decide +kernel,R9.all⟩
  · exact ⟨9,R10.data,by decide +kernel,by decide +kernel,by decide +kernel,R10.all⟩
  · exact ⟨11,R11.data,by decide +kernel,by decide +kernel,by decide +kernel,R11.all⟩
  · exact ⟨9,R12.data,by decide +kernel,by decide +kernel,by decide +kernel,R12.all⟩
  · exact ⟨12,R13.data,by decide +kernel,by decide +kernel,by decide +kernel,R13.all⟩
  · exact ⟨9,R14.data,by decide +kernel,by decide +kernel,by decide +kernel,R14.all⟩
  · exact ⟨10,R15.data,by decide +kernel,by decide +kernel,by decide +kernel,R15.all⟩
  · exact ⟨10,R16.data,by decide +kernel,by decide +kernel,by decide +kernel,R16.all⟩
  · exact ⟨9,R17.data,by decide +kernel,by decide +kernel,by decide +kernel,R17.all⟩
  · exact ⟨10,R18.data,by decide +kernel,by decide +kernel,by decide +kernel,R18.all⟩
  · exact ⟨9,R19.data,by decide +kernel,by decide +kernel,by decide +kernel,R19.all⟩
  · exact ⟨9,R20.data,by decide +kernel,by decide +kernel,by decide +kernel,R20.all⟩
  · exact ⟨11,R21.data,by decide +kernel,by decide +kernel,by decide +kernel,R21.all⟩
  · exact ⟨9,R22.data,by decide +kernel,by decide +kernel,by decide +kernel,R22.all⟩
  · exact ⟨11,R23.data,by decide +kernel,by decide +kernel,by decide +kernel,R23.all⟩
  · exact ⟨11,R24.data,by decide +kernel,by decide +kernel,by decide +kernel,R24.all⟩
  · exact ⟨11,R25.data,by decide +kernel,by decide +kernel,by decide +kernel,R25.all⟩
  · exact ⟨12,R26.data,by decide +kernel,by decide +kernel,by decide +kernel,R26.all⟩
  · exact ⟨9,R27.data,by decide +kernel,by decide +kernel,by decide +kernel,R27.all⟩
  · exact ⟨10,R28.data,by decide +kernel,by decide +kernel,by decide +kernel,R28.all⟩
  · exact ⟨11,R29.data,by decide +kernel,by decide +kernel,by decide +kernel,R29.all⟩
  · exact ⟨11,R30.data,by decide +kernel,by decide +kernel,by decide +kernel,R30.all⟩
  · exact ⟨12,R31.data,by decide +kernel,by decide +kernel,by decide +kernel,R31.all⟩
  · exact ⟨12,R32.data,by decide +kernel,by decide +kernel,by decide +kernel,R32.all⟩
  · exact ⟨11,R33.data,by decide +kernel,by decide +kernel,by decide +kernel,R33.all⟩
  · exact ⟨9,R34.data,by decide +kernel,by decide +kernel,by decide +kernel,R34.all⟩
  · exact ⟨12,R35.data,by decide +kernel,by decide +kernel,by decide +kernel,R35.all⟩
  · exact ⟨7,R36.data,by decide +kernel,by decide +kernel,by decide +kernel,R36.all⟩
  · exact ⟨11,R37.data,by decide +kernel,by decide +kernel,by decide +kernel,R37.all⟩
  · exact ⟨13,R38.data,by decide +kernel,by decide +kernel,by decide +kernel,R38.all⟩
  · exact ⟨12,R39.data,by decide +kernel,by decide +kernel,by decide +kernel,R39.all⟩
  · exact ⟨11,R40.data,by decide +kernel,by decide +kernel,by decide +kernel,R40.all⟩
  · exact ⟨9,R41.data,by decide +kernel,by decide +kernel,by decide +kernel,R41.all⟩
  · exact ⟨9,R42.data,by decide +kernel,by decide +kernel,by decide +kernel,R42.all⟩
  · exact ⟨9,R43.data,by decide +kernel,by decide +kernel,by decide +kernel,R43.all⟩
  · exact ⟨9,R44.data,by decide +kernel,by decide +kernel,by decide +kernel,R44.all⟩
  · exact ⟨12,R45.data,by decide +kernel,by decide +kernel,by decide +kernel,R45.all⟩
  · exact ⟨13,R46.data,by decide +kernel,by decide +kernel,by decide +kernel,R46.all⟩
  · exact ⟨12,R47.data,by decide +kernel,by decide +kernel,by decide +kernel,R47.all⟩
  · exact ⟨13,R48.data,by decide +kernel,by decide +kernel,by decide +kernel,R48.all⟩
  · exact ⟨12,R49.data,by decide +kernel,by decide +kernel,by decide +kernel,R49.all⟩
  · exact ⟨12,R50.data,by decide +kernel,by decide +kernel,by decide +kernel,R50.all⟩
  · exact ⟨15,R51.data,by decide +kernel,by decide +kernel,by decide +kernel,R51.all⟩
  · exact ⟨17,R52.data,by decide +kernel,by decide +kernel,by decide +kernel,R52.all⟩
  · exact ⟨13,R53.data,by decide +kernel,by decide +kernel,by decide +kernel,R53.all⟩
  · exact ⟨13,R54.data,by decide +kernel,by decide +kernel,by decide +kernel,R54.all⟩
  · exact ⟨11,R55.data,by decide +kernel,by decide +kernel,by decide +kernel,R55.all⟩
  · exact ⟨10,R56.data,by decide +kernel,by decide +kernel,by decide +kernel,R56.all⟩
  · exact ⟨12,R57.data,by decide +kernel,by decide +kernel,by decide +kernel,R57.all⟩
  · exact ⟨11,R58.data,by decide +kernel,by decide +kernel,by decide +kernel,R58.all⟩
  · exact ⟨10,R59.data,by decide +kernel,by decide +kernel,by decide +kernel,R59.all⟩
  · exact ⟨8,R60.data,by decide +kernel,by decide +kernel,by decide +kernel,R60.all⟩
  · exact ⟨13,R61.data,by decide +kernel,by decide +kernel,by decide +kernel,R61.all⟩
  · exact ⟨10,R62.data,by decide +kernel,by decide +kernel,by decide +kernel,R62.all⟩
  · exact ⟨10,R63.data,by decide +kernel,by decide +kernel,by decide +kernel,R63.all⟩
  · exact ⟨11,R64.data,by decide +kernel,by decide +kernel,by decide +kernel,R64.all⟩
  · exact ⟨13,R65.data,by decide +kernel,by decide +kernel,by decide +kernel,R65.all⟩
  · exact ⟨16,R66.data,by decide +kernel,by decide +kernel,by decide +kernel,R66.all⟩
  · exact ⟨9,R67.data,by decide +kernel,by decide +kernel,by decide +kernel,R67.all⟩
  · exact ⟨10,R68.data,by decide +kernel,by decide +kernel,by decide +kernel,R68.all⟩
  · exact ⟨12,R69.data,by decide +kernel,by decide +kernel,by decide +kernel,R69.all⟩
  · exact ⟨10,R70.data,by decide +kernel,by decide +kernel,by decide +kernel,R70.all⟩
  · exact ⟨10,R71.data,by decide +kernel,by decide +kernel,by decide +kernel,R71.all⟩
  · exact ⟨9,R72.data,by decide +kernel,by decide +kernel,by decide +kernel,R72.all⟩
  · exact ⟨10,R73.data,by decide +kernel,by decide +kernel,by decide +kernel,R73.all⟩
  · exact ⟨12,R74.data,by decide +kernel,by decide +kernel,by decide +kernel,R74.all⟩
  · exact ⟨10,R75.data,by decide +kernel,by decide +kernel,by decide +kernel,R75.all⟩
  · exact ⟨9,R76.data,by decide +kernel,by decide +kernel,by decide +kernel,R76.all⟩
  · exact ⟨11,R77.data,by decide +kernel,by decide +kernel,by decide +kernel,R77.all⟩
  · exact ⟨13,R78.data,by decide +kernel,by decide +kernel,by decide +kernel,R78.all⟩
  · exact ⟨12,R79.data,by decide +kernel,by decide +kernel,by decide +kernel,R79.all⟩
  · exact ⟨11,R80.data,by decide +kernel,by decide +kernel,by decide +kernel,R80.all⟩
  · exact ⟨11,R81.data,by decide +kernel,by decide +kernel,by decide +kernel,R81.all⟩
  · exact ⟨12,R82.data,by decide +kernel,by decide +kernel,by decide +kernel,R82.all⟩
  · exact ⟨12,R83.data,by decide +kernel,by decide +kernel,by decide +kernel,R83.all⟩
  · exact ⟨13,R84.data,by decide +kernel,by decide +kernel,by decide +kernel,R84.all⟩
  · exact ⟨10,R85.data,by decide +kernel,by decide +kernel,by decide +kernel,R85.all⟩
  · exact ⟨9,R86.data,by decide +kernel,by decide +kernel,by decide +kernel,R86.all⟩
  · exact ⟨9,R87.data,by decide +kernel,by decide +kernel,by decide +kernel,R87.all⟩
  · exact ⟨12,R88.data,by decide +kernel,by decide +kernel,by decide +kernel,R88.all⟩
  · exact ⟨12,R89.data,by decide +kernel,by decide +kernel,by decide +kernel,R89.all⟩
  · exact ⟨11,R90.data,by decide +kernel,by decide +kernel,by decide +kernel,R90.all⟩
  · exact ⟨9,R91.data,by decide +kernel,by decide +kernel,by decide +kernel,R91.all⟩
  · exact ⟨12,R92.data,by decide +kernel,by decide +kernel,by decide +kernel,R92.all⟩
  · exact ⟨9,R93.data,by decide +kernel,by decide +kernel,by decide +kernel,R93.all⟩
  · exact ⟨8,R94.data,by decide +kernel,by decide +kernel,by decide +kernel,R94.all⟩
  · exact ⟨12,R95.data,by decide +kernel,by decide +kernel,by decide +kernel,R95.all⟩

end EFL13M33Three.TriFive
