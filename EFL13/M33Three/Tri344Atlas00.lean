module
public import EFL13.M33Three.Tri344Norm
public import EFL13.M33Three.Tri344Targets
public import EFL13.M33Three.Tri344Block000
public import EFL13.M33Three.Tri344Block001
public import EFL13.M33Three.Tri344Block002
public import EFL13.M33Three.Tri344Block003
public import EFL13.M33Three.Tri344Block004
public import EFL13.M33Three.Tri344Block005
public import EFL13.M33Three.Tri344Block006
public import EFL13.M33Three.Tri344Block007
@[expose] public section
namespace EFL13M33Three.Tri344
open NineSplit NineSplit.Rise344 EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets0 : Layer := [s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6,s7_7,s7_8,s7_9,s7_10,s7_11,s7_12,s7_13,s7_14,s7_15,s7_16,s7_17,s7_18,s7_19,s7_20,s7_21,s7_22,s7_23,s7_24,s7_25,s7_26,s7_27,s7_28,s7_29,s7_30,s7_31,s7_32,s7_33,s7_34,s7_35,s7_36,s7_37,s7_38,s7_39,s7_40,s7_41,s7_42,s7_43,s7_44,s7_45,s7_46,s7_47,s7_48,s7_49,s7_50,s7_51,s7_52,s7_53,s7_54,s7_55,s7_56,s7_57,s7_58,s7_59,s7_60,s7_61,s7_62,s7_63,s7_64,s7_65,s7_66,s7_67,s7_68,s7_69,s7_70,s7_71,s7_72,s7_73,s7_74,s7_75,s7_76,s7_77,s7_78,s7_79,s7_80,s7_81,s7_82,s7_83,s7_84,s7_85,s7_86,s7_87,s7_88,s7_89,s7_90,s7_91,s7_92,s7_93,s7_94,s7_95]
theorem covers0 : ∀ s ∈ targets0, Catalogue7 s := by
  intro s h
  simp only [targets0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨19,R0.data,by decide +kernel,by decide +kernel,by decide +kernel,R0.all⟩
  · exact ⟨16,R1.data,by decide +kernel,by decide +kernel,by decide +kernel,R1.all⟩
  · exact ⟨21,R2.data,by decide +kernel,by decide +kernel,by decide +kernel,R2.all⟩
  · exact ⟨16,R3.data,by decide +kernel,by decide +kernel,by decide +kernel,R3.all⟩
  · exact ⟨21,R4.data,by decide +kernel,by decide +kernel,by decide +kernel,R4.all⟩
  · exact ⟨16,R5.data,by decide +kernel,by decide +kernel,by decide +kernel,R5.all⟩
  · exact ⟨23,R6.data,by decide +kernel,by decide +kernel,by decide +kernel,R6.all⟩
  · exact ⟨17,R7.data,by decide +kernel,by decide +kernel,by decide +kernel,R7.all⟩
  · exact ⟨23,R8.data,by decide +kernel,by decide +kernel,by decide +kernel,R8.all⟩
  · exact ⟨19,R9.data,by decide +kernel,by decide +kernel,by decide +kernel,R9.all⟩
  · exact ⟨22,R10.data,by decide +kernel,by decide +kernel,by decide +kernel,R10.all⟩
  · exact ⟨20,R11.data,by decide +kernel,by decide +kernel,by decide +kernel,R11.all⟩
  · exact ⟨25,R12.data,by decide +kernel,by decide +kernel,by decide +kernel,R12.all⟩
  · exact ⟨19,R13.data,by decide +kernel,by decide +kernel,by decide +kernel,R13.all⟩
  · exact ⟨17,R14.data,by decide +kernel,by decide +kernel,by decide +kernel,R14.all⟩
  · exact ⟨24,R15.data,by decide +kernel,by decide +kernel,by decide +kernel,R15.all⟩
  · exact ⟨22,R16.data,by decide +kernel,by decide +kernel,by decide +kernel,R16.all⟩
  · exact ⟨22,R17.data,by decide +kernel,by decide +kernel,by decide +kernel,R17.all⟩
  · exact ⟨17,R18.data,by decide +kernel,by decide +kernel,by decide +kernel,R18.all⟩
  · exact ⟨21,R19.data,by decide +kernel,by decide +kernel,by decide +kernel,R19.all⟩
  · exact ⟨22,R20.data,by decide +kernel,by decide +kernel,by decide +kernel,R20.all⟩
  · exact ⟨18,R21.data,by decide +kernel,by decide +kernel,by decide +kernel,R21.all⟩
  · exact ⟨20,R22.data,by decide +kernel,by decide +kernel,by decide +kernel,R22.all⟩
  · exact ⟨17,R23.data,by decide +kernel,by decide +kernel,by decide +kernel,R23.all⟩
  · exact ⟨18,R24.data,by decide +kernel,by decide +kernel,by decide +kernel,R24.all⟩
  · exact ⟨23,R25.data,by decide +kernel,by decide +kernel,by decide +kernel,R25.all⟩
  · exact ⟨22,R26.data,by decide +kernel,by decide +kernel,by decide +kernel,R26.all⟩
  · exact ⟨19,R27.data,by decide +kernel,by decide +kernel,by decide +kernel,R27.all⟩
  · exact ⟨20,R28.data,by decide +kernel,by decide +kernel,by decide +kernel,R28.all⟩
  · exact ⟨22,R29.data,by decide +kernel,by decide +kernel,by decide +kernel,R29.all⟩
  · exact ⟨19,R30.data,by decide +kernel,by decide +kernel,by decide +kernel,R30.all⟩
  · exact ⟨17,R31.data,by decide +kernel,by decide +kernel,by decide +kernel,R31.all⟩
  · exact ⟨22,R32.data,by decide +kernel,by decide +kernel,by decide +kernel,R32.all⟩
  · exact ⟨21,R33.data,by decide +kernel,by decide +kernel,by decide +kernel,R33.all⟩
  · exact ⟨15,R34.data,by decide +kernel,by decide +kernel,by decide +kernel,R34.all⟩
  · exact ⟨15,R35.data,by decide +kernel,by decide +kernel,by decide +kernel,R35.all⟩
  · exact ⟨21,R36.data,by decide +kernel,by decide +kernel,by decide +kernel,R36.all⟩
  · exact ⟨22,R37.data,by decide +kernel,by decide +kernel,by decide +kernel,R37.all⟩
  · exact ⟨23,R38.data,by decide +kernel,by decide +kernel,by decide +kernel,R38.all⟩
  · exact ⟨19,R39.data,by decide +kernel,by decide +kernel,by decide +kernel,R39.all⟩
  · exact ⟨17,R40.data,by decide +kernel,by decide +kernel,by decide +kernel,R40.all⟩
  · exact ⟨21,R41.data,by decide +kernel,by decide +kernel,by decide +kernel,R41.all⟩
  · exact ⟨19,R42.data,by decide +kernel,by decide +kernel,by decide +kernel,R42.all⟩
  · exact ⟨21,R43.data,by decide +kernel,by decide +kernel,by decide +kernel,R43.all⟩
  · exact ⟨17,R44.data,by decide +kernel,by decide +kernel,by decide +kernel,R44.all⟩
  · exact ⟨21,R45.data,by decide +kernel,by decide +kernel,by decide +kernel,R45.all⟩
  · exact ⟨19,R46.data,by decide +kernel,by decide +kernel,by decide +kernel,R46.all⟩
  · exact ⟨20,R47.data,by decide +kernel,by decide +kernel,by decide +kernel,R47.all⟩
  · exact ⟨22,R48.data,by decide +kernel,by decide +kernel,by decide +kernel,R48.all⟩
  · exact ⟨20,R49.data,by decide +kernel,by decide +kernel,by decide +kernel,R49.all⟩
  · exact ⟨22,R50.data,by decide +kernel,by decide +kernel,by decide +kernel,R50.all⟩
  · exact ⟨16,R51.data,by decide +kernel,by decide +kernel,by decide +kernel,R51.all⟩
  · exact ⟨19,R52.data,by decide +kernel,by decide +kernel,by decide +kernel,R52.all⟩
  · exact ⟨20,R53.data,by decide +kernel,by decide +kernel,by decide +kernel,R53.all⟩
  · exact ⟨16,R54.data,by decide +kernel,by decide +kernel,by decide +kernel,R54.all⟩
  · exact ⟨17,R55.data,by decide +kernel,by decide +kernel,by decide +kernel,R55.all⟩
  · exact ⟨17,R56.data,by decide +kernel,by decide +kernel,by decide +kernel,R56.all⟩
  · exact ⟨24,R57.data,by decide +kernel,by decide +kernel,by decide +kernel,R57.all⟩
  · exact ⟨14,R58.data,by decide +kernel,by decide +kernel,by decide +kernel,R58.all⟩
  · exact ⟨21,R59.data,by decide +kernel,by decide +kernel,by decide +kernel,R59.all⟩
  · exact ⟨17,R60.data,by decide +kernel,by decide +kernel,by decide +kernel,R60.all⟩
  · exact ⟨21,R61.data,by decide +kernel,by decide +kernel,by decide +kernel,R61.all⟩
  · exact ⟨25,R62.data,by decide +kernel,by decide +kernel,by decide +kernel,R62.all⟩
  · exact ⟨16,R63.data,by decide +kernel,by decide +kernel,by decide +kernel,R63.all⟩
  · exact ⟨22,R64.data,by decide +kernel,by decide +kernel,by decide +kernel,R64.all⟩
  · exact ⟨22,R65.data,by decide +kernel,by decide +kernel,by decide +kernel,R65.all⟩
  · exact ⟨19,R66.data,by decide +kernel,by decide +kernel,by decide +kernel,R66.all⟩
  · exact ⟨19,R67.data,by decide +kernel,by decide +kernel,by decide +kernel,R67.all⟩
  · exact ⟨25,R68.data,by decide +kernel,by decide +kernel,by decide +kernel,R68.all⟩
  · exact ⟨21,R69.data,by decide +kernel,by decide +kernel,by decide +kernel,R69.all⟩
  · exact ⟨22,R70.data,by decide +kernel,by decide +kernel,by decide +kernel,R70.all⟩
  · exact ⟨18,R71.data,by decide +kernel,by decide +kernel,by decide +kernel,R71.all⟩
  · exact ⟨17,R72.data,by decide +kernel,by decide +kernel,by decide +kernel,R72.all⟩
  · exact ⟨20,R73.data,by decide +kernel,by decide +kernel,by decide +kernel,R73.all⟩
  · exact ⟨19,R74.data,by decide +kernel,by decide +kernel,by decide +kernel,R74.all⟩
  · exact ⟨23,R75.data,by decide +kernel,by decide +kernel,by decide +kernel,R75.all⟩
  · exact ⟨20,R76.data,by decide +kernel,by decide +kernel,by decide +kernel,R76.all⟩
  · exact ⟨21,R77.data,by decide +kernel,by decide +kernel,by decide +kernel,R77.all⟩
  · exact ⟨21,R78.data,by decide +kernel,by decide +kernel,by decide +kernel,R78.all⟩
  · exact ⟨18,R79.data,by decide +kernel,by decide +kernel,by decide +kernel,R79.all⟩
  · exact ⟨24,R80.data,by decide +kernel,by decide +kernel,by decide +kernel,R80.all⟩
  · exact ⟨17,R81.data,by decide +kernel,by decide +kernel,by decide +kernel,R81.all⟩
  · exact ⟨17,R82.data,by decide +kernel,by decide +kernel,by decide +kernel,R82.all⟩
  · exact ⟨19,R83.data,by decide +kernel,by decide +kernel,by decide +kernel,R83.all⟩
  · exact ⟨16,R84.data,by decide +kernel,by decide +kernel,by decide +kernel,R84.all⟩
  · exact ⟨27,R85.data,by decide +kernel,by decide +kernel,by decide +kernel,R85.all⟩
  · exact ⟨21,R86.data,by decide +kernel,by decide +kernel,by decide +kernel,R86.all⟩
  · exact ⟨13,R87.data,by decide +kernel,by decide +kernel,by decide +kernel,R87.all⟩
  · exact ⟨16,R88.data,by decide +kernel,by decide +kernel,by decide +kernel,R88.all⟩
  · exact ⟨22,R89.data,by decide +kernel,by decide +kernel,by decide +kernel,R89.all⟩
  · exact ⟨16,R90.data,by decide +kernel,by decide +kernel,by decide +kernel,R90.all⟩
  · exact ⟨20,R91.data,by decide +kernel,by decide +kernel,by decide +kernel,R91.all⟩
  · exact ⟨19,R92.data,by decide +kernel,by decide +kernel,by decide +kernel,R92.all⟩
  · exact ⟨25,R93.data,by decide +kernel,by decide +kernel,by decide +kernel,R93.all⟩
  · exact ⟨19,R94.data,by decide +kernel,by decide +kernel,by decide +kernel,R94.all⟩
  · exact ⟨17,R95.data,by decide +kernel,by decide +kernel,by decide +kernel,R95.all⟩

end EFL13M33Three.Tri344
