module
public import EFL13.M33Three.Tri344Norm
public import EFL13.M33Three.Tri344Targets
public import EFL13.M33Three.Tri344Block080
public import EFL13.M33Three.Tri344Block081
public import EFL13.M33Three.Tri344Block082
public import EFL13.M33Three.Tri344Block083
public import EFL13.M33Three.Tri344Block084
public import EFL13.M33Three.Tri344Block085
public import EFL13.M33Three.Tri344Block086
public import EFL13.M33Three.Tri344Block087
@[expose] public section
namespace EFL13M33Three.Tri344
open NineSplit NineSplit.Rise344 EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets10 : Layer := [s7_960,s7_961,s7_962,s7_963,s7_964,s7_965,s7_966,s7_967,s7_968,s7_969,s7_970,s7_971,s7_972,s7_973,s7_974,s7_975,s7_976,s7_977,s7_978,s7_979,s7_980,s7_981,s7_982,s7_983,s7_984,s7_985,s7_986,s7_987,s7_988,s7_989,s7_990,s7_991,s7_992,s7_993,s7_994,s7_995,s7_996,s7_997,s7_998,s7_999,s7_1000,s7_1001,s7_1002,s7_1003,s7_1004,s7_1005,s7_1006,s7_1007,s7_1008,s7_1009,s7_1010,s7_1011,s7_1012,s7_1013,s7_1014,s7_1015,s7_1016,s7_1017,s7_1018,s7_1019,s7_1020,s7_1021,s7_1022,s7_1023,s7_1024,s7_1025,s7_1026,s7_1027,s7_1028,s7_1029,s7_1030,s7_1031,s7_1032,s7_1033,s7_1034,s7_1035,s7_1036,s7_1037,s7_1038,s7_1039,s7_1040,s7_1041,s7_1042,s7_1043,s7_1044,s7_1045,s7_1046,s7_1047,s7_1048,s7_1049,s7_1050,s7_1051,s7_1052,s7_1053,s7_1054,s7_1055]
theorem covers10 : ∀ s ∈ targets10, Catalogue7 s := by
  intro s h
  simp only [targets10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨25,R960.data,by decide +kernel,by decide +kernel,by decide +kernel,R960.all⟩
  · exact ⟨19,R961.data,by decide +kernel,by decide +kernel,by decide +kernel,R961.all⟩
  · exact ⟨24,R962.data,by decide +kernel,by decide +kernel,by decide +kernel,R962.all⟩
  · exact ⟨21,R963.data,by decide +kernel,by decide +kernel,by decide +kernel,R963.all⟩
  · exact ⟨21,R964.data,by decide +kernel,by decide +kernel,by decide +kernel,R964.all⟩
  · exact ⟨21,R965.data,by decide +kernel,by decide +kernel,by decide +kernel,R965.all⟩
  · exact ⟨21,R966.data,by decide +kernel,by decide +kernel,by decide +kernel,R966.all⟩
  · exact ⟨18,R967.data,by decide +kernel,by decide +kernel,by decide +kernel,R967.all⟩
  · exact ⟨20,R968.data,by decide +kernel,by decide +kernel,by decide +kernel,R968.all⟩
  · exact ⟨20,R969.data,by decide +kernel,by decide +kernel,by decide +kernel,R969.all⟩
  · exact ⟨17,R970.data,by decide +kernel,by decide +kernel,by decide +kernel,R970.all⟩
  · exact ⟨22,R971.data,by decide +kernel,by decide +kernel,by decide +kernel,R971.all⟩
  · exact ⟨19,R972.data,by decide +kernel,by decide +kernel,by decide +kernel,R972.all⟩
  · exact ⟨20,R973.data,by decide +kernel,by decide +kernel,by decide +kernel,R973.all⟩
  · exact ⟨22,R974.data,by decide +kernel,by decide +kernel,by decide +kernel,R974.all⟩
  · exact ⟨19,R975.data,by decide +kernel,by decide +kernel,by decide +kernel,R975.all⟩
  · exact ⟨19,R976.data,by decide +kernel,by decide +kernel,by decide +kernel,R976.all⟩
  · exact ⟨22,R977.data,by decide +kernel,by decide +kernel,by decide +kernel,R977.all⟩
  · exact ⟨17,R978.data,by decide +kernel,by decide +kernel,by decide +kernel,R978.all⟩
  · exact ⟨19,R979.data,by decide +kernel,by decide +kernel,by decide +kernel,R979.all⟩
  · exact ⟨22,R980.data,by decide +kernel,by decide +kernel,by decide +kernel,R980.all⟩
  · exact ⟨19,R981.data,by decide +kernel,by decide +kernel,by decide +kernel,R981.all⟩
  · exact ⟨21,R982.data,by decide +kernel,by decide +kernel,by decide +kernel,R982.all⟩
  · exact ⟨24,R983.data,by decide +kernel,by decide +kernel,by decide +kernel,R983.all⟩
  · exact ⟨19,R984.data,by decide +kernel,by decide +kernel,by decide +kernel,R984.all⟩
  · exact ⟨20,R985.data,by decide +kernel,by decide +kernel,by decide +kernel,R985.all⟩
  · exact ⟨20,R986.data,by decide +kernel,by decide +kernel,by decide +kernel,R986.all⟩
  · exact ⟨19,R987.data,by decide +kernel,by decide +kernel,by decide +kernel,R987.all⟩
  · exact ⟨18,R988.data,by decide +kernel,by decide +kernel,by decide +kernel,R988.all⟩
  · exact ⟨18,R989.data,by decide +kernel,by decide +kernel,by decide +kernel,R989.all⟩
  · exact ⟨19,R990.data,by decide +kernel,by decide +kernel,by decide +kernel,R990.all⟩
  · exact ⟨20,R991.data,by decide +kernel,by decide +kernel,by decide +kernel,R991.all⟩
  · exact ⟨18,R992.data,by decide +kernel,by decide +kernel,by decide +kernel,R992.all⟩
  · exact ⟨23,R993.data,by decide +kernel,by decide +kernel,by decide +kernel,R993.all⟩
  · exact ⟨21,R994.data,by decide +kernel,by decide +kernel,by decide +kernel,R994.all⟩
  · exact ⟨23,R995.data,by decide +kernel,by decide +kernel,by decide +kernel,R995.all⟩
  · exact ⟨19,R996.data,by decide +kernel,by decide +kernel,by decide +kernel,R996.all⟩
  · exact ⟨23,R997.data,by decide +kernel,by decide +kernel,by decide +kernel,R997.all⟩
  · exact ⟨16,R998.data,by decide +kernel,by decide +kernel,by decide +kernel,R998.all⟩
  · exact ⟨22,R999.data,by decide +kernel,by decide +kernel,by decide +kernel,R999.all⟩
  · exact ⟨17,R1000.data,by decide +kernel,by decide +kernel,by decide +kernel,R1000.all⟩
  · exact ⟨20,R1001.data,by decide +kernel,by decide +kernel,by decide +kernel,R1001.all⟩
  · exact ⟨21,R1002.data,by decide +kernel,by decide +kernel,by decide +kernel,R1002.all⟩
  · exact ⟨19,R1003.data,by decide +kernel,by decide +kernel,by decide +kernel,R1003.all⟩
  · exact ⟨20,R1004.data,by decide +kernel,by decide +kernel,by decide +kernel,R1004.all⟩
  · exact ⟨23,R1005.data,by decide +kernel,by decide +kernel,by decide +kernel,R1005.all⟩
  · exact ⟨20,R1006.data,by decide +kernel,by decide +kernel,by decide +kernel,R1006.all⟩
  · exact ⟨19,R1007.data,by decide +kernel,by decide +kernel,by decide +kernel,R1007.all⟩
  · exact ⟨16,R1008.data,by decide +kernel,by decide +kernel,by decide +kernel,R1008.all⟩
  · exact ⟨22,R1009.data,by decide +kernel,by decide +kernel,by decide +kernel,R1009.all⟩
  · exact ⟨22,R1010.data,by decide +kernel,by decide +kernel,by decide +kernel,R1010.all⟩
  · exact ⟨17,R1011.data,by decide +kernel,by decide +kernel,by decide +kernel,R1011.all⟩
  · exact ⟨17,R1012.data,by decide +kernel,by decide +kernel,by decide +kernel,R1012.all⟩
  · exact ⟨18,R1013.data,by decide +kernel,by decide +kernel,by decide +kernel,R1013.all⟩
  · exact ⟨21,R1014.data,by decide +kernel,by decide +kernel,by decide +kernel,R1014.all⟩
  · exact ⟨21,R1015.data,by decide +kernel,by decide +kernel,by decide +kernel,R1015.all⟩
  · exact ⟨21,R1016.data,by decide +kernel,by decide +kernel,by decide +kernel,R1016.all⟩
  · exact ⟨21,R1017.data,by decide +kernel,by decide +kernel,by decide +kernel,R1017.all⟩
  · exact ⟨24,R1018.data,by decide +kernel,by decide +kernel,by decide +kernel,R1018.all⟩
  · exact ⟨28,R1019.data,by decide +kernel,by decide +kernel,by decide +kernel,R1019.all⟩
  · exact ⟨22,R1020.data,by decide +kernel,by decide +kernel,by decide +kernel,R1020.all⟩
  · exact ⟨19,R1021.data,by decide +kernel,by decide +kernel,by decide +kernel,R1021.all⟩
  · exact ⟨22,R1022.data,by decide +kernel,by decide +kernel,by decide +kernel,R1022.all⟩
  · exact ⟨21,R1023.data,by decide +kernel,by decide +kernel,by decide +kernel,R1023.all⟩
  · exact ⟨21,R1024.data,by decide +kernel,by decide +kernel,by decide +kernel,R1024.all⟩
  · exact ⟨25,R1025.data,by decide +kernel,by decide +kernel,by decide +kernel,R1025.all⟩
  · exact ⟨19,R1026.data,by decide +kernel,by decide +kernel,by decide +kernel,R1026.all⟩
  · exact ⟨25,R1027.data,by decide +kernel,by decide +kernel,by decide +kernel,R1027.all⟩
  · exact ⟨22,R1028.data,by decide +kernel,by decide +kernel,by decide +kernel,R1028.all⟩
  · exact ⟨21,R1029.data,by decide +kernel,by decide +kernel,by decide +kernel,R1029.all⟩
  · exact ⟨19,R1030.data,by decide +kernel,by decide +kernel,by decide +kernel,R1030.all⟩
  · exact ⟨22,R1031.data,by decide +kernel,by decide +kernel,by decide +kernel,R1031.all⟩
  · exact ⟨19,R1032.data,by decide +kernel,by decide +kernel,by decide +kernel,R1032.all⟩
  · exact ⟨21,R1033.data,by decide +kernel,by decide +kernel,by decide +kernel,R1033.all⟩
  · exact ⟨21,R1034.data,by decide +kernel,by decide +kernel,by decide +kernel,R1034.all⟩
  · exact ⟨24,R1035.data,by decide +kernel,by decide +kernel,by decide +kernel,R1035.all⟩
  · exact ⟨18,R1036.data,by decide +kernel,by decide +kernel,by decide +kernel,R1036.all⟩
  · exact ⟨21,R1037.data,by decide +kernel,by decide +kernel,by decide +kernel,R1037.all⟩
  · exact ⟨22,R1038.data,by decide +kernel,by decide +kernel,by decide +kernel,R1038.all⟩
  · exact ⟨21,R1039.data,by decide +kernel,by decide +kernel,by decide +kernel,R1039.all⟩
  · exact ⟨20,R1040.data,by decide +kernel,by decide +kernel,by decide +kernel,R1040.all⟩
  · exact ⟨21,R1041.data,by decide +kernel,by decide +kernel,by decide +kernel,R1041.all⟩
  · exact ⟨27,R1042.data,by decide +kernel,by decide +kernel,by decide +kernel,R1042.all⟩
  · exact ⟨19,R1043.data,by decide +kernel,by decide +kernel,by decide +kernel,R1043.all⟩
  · exact ⟨19,R1044.data,by decide +kernel,by decide +kernel,by decide +kernel,R1044.all⟩
  · exact ⟨22,R1045.data,by decide +kernel,by decide +kernel,by decide +kernel,R1045.all⟩
  · exact ⟨19,R1046.data,by decide +kernel,by decide +kernel,by decide +kernel,R1046.all⟩
  · exact ⟨23,R1047.data,by decide +kernel,by decide +kernel,by decide +kernel,R1047.all⟩
  · exact ⟨23,R1048.data,by decide +kernel,by decide +kernel,by decide +kernel,R1048.all⟩
  · exact ⟨19,R1049.data,by decide +kernel,by decide +kernel,by decide +kernel,R1049.all⟩
  · exact ⟨20,R1050.data,by decide +kernel,by decide +kernel,by decide +kernel,R1050.all⟩
  · exact ⟨17,R1051.data,by decide +kernel,by decide +kernel,by decide +kernel,R1051.all⟩
  · exact ⟨17,R1052.data,by decide +kernel,by decide +kernel,by decide +kernel,R1052.all⟩
  · exact ⟨24,R1053.data,by decide +kernel,by decide +kernel,by decide +kernel,R1053.all⟩
  · exact ⟨21,R1054.data,by decide +kernel,by decide +kernel,by decide +kernel,R1054.all⟩
  · exact ⟨19,R1055.data,by decide +kernel,by decide +kernel,by decide +kernel,R1055.all⟩

end EFL13M33Three.Tri344
