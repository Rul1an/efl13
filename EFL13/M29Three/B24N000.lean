module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B24N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0_0 : Cert := .fork 0 4 [.fork 0 5 [.fork 1 6 [.fork 1 9 [.fork 4 9 [.fork 5 9 [.fork 7 9 [.fork 2 5 [.fork 3 5 [.fork 4 6 [.fork 2 4 [.leaf 1382836901664124940165237043288249608770062]]],.fork 3 5 [.fork 4 8 [.leaf 22835623474017253639247383028739564277528751]]]]]]],.fork 1 9 [.fork 5 9 [.fork 4 9 [.fork 7 9 [.fork 2 4 [.fork 3 4 [.fork 5 6 [.fork 2 5 [.leaf 1382836901586610276150160230968140523669903]]],.fork 3 4 [.fork 5 8 [.leaf 22835625926304216588894844544339024632941755]]]]]]]]],.fork 0 5 [.fork 1 6 [.fork 1 9 [.fork 5 9 [.fork 4 9 [.fork 7 9 [.fork 2 4 [.fork 3 4 [.fork 5 6 [.fork 2 5 [.leaf 1382836901664124940165237043288122354777586]]],.fork 3 4 [.fork 5 8 [.leaf 22835623474017253639247375043740273656907963]]]]]]],.fork 1 9 [.fork 4 9 [.fork 5 9 [.fork 7 9 [.fork 2 5 [.fork 3 5 [.fork 4 6 [.fork 2 4 [.leaf 1382836901586610276150575450932143573898211]]],.fork 3 5 [.fork 4 8 [.leaf 22835625926304216588894852529338315253562543]]]]]]]]]]
private def T0 : Cert := T0_0
def k0 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 15, 178, 833]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1_0 : Cert := .fork 1 6 [.fork 1 9 [.fork 5 6 [.fork 2 3 [.fork 2 10 [.fork 2 4 [.fork 6 7 [.fork 3 12 [.fork 3 7 [.leaf 341925342211966887438980135613424133560840]]]]],.fork 2 6 [.fork 6 7 [.fork 2 8 [.fork 10 12 [.fork 7 10 [.leaf 1970232727669861775622388779804810624843146]]]]]],.fork 2 4 [.fork 2 10 [.fork 2 3 [.fork 6 7 [.fork 4 12 [.fork 4 7 [.leaf 341925342211966887438940210616873142770380]]]]],.fork 2 6 [.fork 6 7 [.fork 2 8 [.fork 10 12 [.fork 7 10 [.leaf 1970442835285630496969048463833629773916718]]]]]]]],.fork 1 9 [.fork 2 6 [.fork 2 4 [.fork 2 10 [.fork 9 10 [.fork 8 10 [.leaf 604642991657984297437404692580921321446797837906]]],.fork 2 8 [.fork 5 6 [.fork 6 7 [.leaf 26937180926220273975527492956944486238460796324],.fork 4 6 [.fork 4 9 [.fork 3 5 [.leaf 943761091007057851806892419140688522182391]]]]]],.fork 2 3 [.fork 2 10 [.fork 9 10 [.fork 8 10 [.leaf 671075427290627998597031739330132377693523414649]]],.fork 2 8 [.fork 5 6 [.fork 6 7 [.leaf 26937180928189729422996558251725423720215988932],.fork 3 6 [.fork 3 9 [.fork 4 5 [.leaf 943761090955223551532927499569914466213187]]]]]]]]]
private def T1_1 : Cert := .fork 1 6 [.fork 1 9 [.fork 2 6 [.fork 2 4 [.fork 2 10 [.fork 9 10 [.fork 8 10 [.leaf 604643003331416807396002102140628919280266357242]]],.fork 2 8 [.fork 5 6 [.fork 6 7 [.leaf 26937180926220345527525043706465479790161283344],.fork 4 6 [.fork 4 9 [.fork 3 5 [.leaf 1108161946703297468492930052330816283123193]]]]]],.fork 2 3 [.fork 2 10 [.fork 9 10 [.fork 8 10 [.leaf 671075421902449757692300931609905243409371520246]]],.fork 2 8 [.fork 5 6 [.fork 6 7 [.leaf 26937180928346929161615554949348256806185971872],.fork 3 6 [.fork 3 9 [.fork 4 5 [.leaf 1108161946651463168218997072757283019786357]]]]]]]],.fork 1 9 [.fork 5 6 [.fork 2 3 [.fork 2 10 [.fork 2 4 [.fork 6 7 [.fork 3 11 [.fork 3 7 [.leaf 341925341281790919279236362697252027229580]]]]],.fork 2 6 [.fork 6 7 [.fork 2 8 [.fork 10 11 [.fork 7 10 [.leaf 1970211474265200487268870172771587483149658]]]]]],.fork 2 4 [.fork 2 10 [.fork 2 3 [.fork 6 7 [.fork 4 11 [.fork 4 7 [.leaf 341925341281790919279196437700701036439120]]]]],.fork 2 6 [.fork 6 7 [.fork 2 8 [.fork 10 11 [.fork 7 10 [.leaf 1970442834355454528809304690917457667585458]]]]]]]]]
private def T1 : Cert := .fork 0 2 [.fork 0 5 [T1_0],.fork 0 5 [T1_1]]
def k1 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 27, 166, 833]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2 : Cert := .fork 0 8 [.fork 0 1 [.fork 8 10 [.fork 7 10 [.fork 9 10 []]]]]
def k2 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 29, 2145, 2944]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3_0 : Cert := .fork 2 5 [.fork 2 6 [.fork 3 5 [.fork 4 5 [.fork 3 6 [.fork 4 6 [.fork 4 8 [.fork 1 4 [.fork 8 10 [.leaf 7992926534705223641544532101660707767539]]]]]],.fork 4 5 [.fork 4 6 [.fork 3 6 [.fork 3 8 [.fork 1 3 [.fork 8 10 [.leaf 7992926534705223641528562103040302540323]]]]]]]],.fork 3 5 [.fork 4 5 [.fork 2 6 [.fork 3 6 [.fork 4 6 [.fork 2 11 [.fork 2 7 [.fork 8 10 [.fork 7 10 [.leaf 145202842380606103194756524348051663041608]]]]]],.fork 4 6 [.fork 3 6 [.fork 4 11 [.fork 4 7 [.leaf 1204997815410968356925646889375506304628478]]]]]],.fork 4 5 [.fork 2 6 [.fork 3 6 [.fork 4 6 [.fork 2 11 [.fork 2 7 [.fork 8 10 [.fork 7 10 [.leaf 145202842380606103299997484423248533337486]]]]]],.fork 3 6 [.fork 4 6 [.fork 3 11 [.fork 3 7 [.leaf 1204997815410968356925645046683357810727774]]]]]]]]
private def T3_1 : Cert := .fork 3 5 [.fork 4 5 [.fork 2 6 [.fork 4 6 [.fork 3 6 [.fork 4 8 [.fork 1 4 [.fork 8 10 [.leaf 7992926534705223646942391635103851676499]]]]],.fork 3 6 [.fork 4 6 [.fork 2 11 [.fork 2 7 [.fork 8 10 [.fork 7 10 [.leaf 145202842380606103299997484426532425479198]]]]]]]],.fork 4 5 [.fork 2 6 [.fork 3 6 [.fork 4 6 [.fork 3 8 [.fork 1 3 [.fork 8 10 [.leaf 7992926534705223646926421636483629125439]]]]],.fork 3 6 [.fork 4 6 [.fork 2 11 [.fork 2 7 [.fork 8 10 [.fork 7 10 [.leaf 145202842380606103300014785258373194508192]]]]]]]]]
private def T3 : Cert := .fork 0 5 [.fork 0 6 [T3_0],.fork 0 1 [.fork 2 5 [T3_1,.fork 2 6 [.fork 1 2 [.fork 2 10 [.fork 3 5 [.fork 4 5 [.fork 4 6 [.fork 3 6 [.fork 4 7 [.leaf 933598139959739701590215437702843106]]]],.fork 1 5 [.fork 3 6 [.fork 4 6 [.fork 3 7 [.leaf 933598139959739693605216127504737742]]]]]],.fork 2 7 [.fork 8 10 [.fork 9 10 []]]]]]]]
def k3 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 29, 2272, 2817]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4_0 : Cert := .fork 9 10 [.fork 3 9 [.fork 4 9 [.fork 4 11 [.fork 3 11 [.fork 2 11 [.fork 7 10 [.fork 8 12 [.leaf 1725091807979598125346697226209320226079125]]]]]],.fork 4 9 [.fork 3 11 [.fork 4 11 [.fork 2 11 [.fork 7 10 [.fork 8 12 [.leaf 1765113740073823920334951916605358970767851]]]]]]],.fork 10 11 [.fork 7 10 [.fork 2 8 [.fork 3 6 [.fork 4 6 [.fork 4 9 [.fork 3 8 [.fork 3 11 []]]],.fork 1 6 [.fork 3 9 [.fork 4 8 [.fork 4 11 []]]]],.fork 2 6 [.fork 2 5 [.fork 3 6 [.fork 4 6 [.fork 3 8 [.fork 4 9 [.leaf 18740939812832074972217888804063504838192]]],.fork 4 6 [.fork 4 8 [.fork 3 9 [.leaf 18740939812832074972667710431871334409817]]]]],.fork 1 2 [.fork 1 6 [.leaf 239156791866387425989335127803047395784464057,.leaf 249364691365069376736946517929337032984194107]]]]]]]
private def T4 : Cert := .fork 0 6 [.fork 0 9 [.fork 9 10 [.fork 3 9 [.fork 4 9 [.fork 3 11 [.fork 4 11 [.fork 2 11 [.fork 7 10 [.fork 4 7 [.leaf 17195754146268912429919672243686084424655777]]]]]],.fork 1 9 [.fork 4 11 [.fork 3 11 [.fork 2 11 [.fork 7 10 [.fork 3 7 [.leaf 17221725806765006797919409424054047413920061]]]]]]]]],.fork 0 1 [T4_0]]
def k4 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 29, 2337, 2752]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5 : Cert := .fork 0 8 [.fork 0 1 [.fork 2 5 [.fork 2 8 [.fork 10 11 [.fork 7 10 [.fork 2 11 [.fork 3 11 []]]]],.fork 3 5 [.fork 4 5 [.fork 3 8 [.fork 4 8 [.fork 2 8 [.fork 2 11 [.fork 2 6 [.fork 1 6 [.leaf 449598580910758626225631420422349100586]]]]]]],.fork 4 5 [.fork 3 8 [.fork 2 8 [.fork 4 8 [.fork 2 11 [.fork 2 6 [.fork 1 6 [.leaf 449598580910758637677741418806269138265]]]]]]]]]]]
def k5 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 29, 2464, 2625]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 0 8 [.fork 0 1 [.fork 8 10 [.fork 3 8 [.fork 4 8 []]]]]
def k6 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 57, 2117, 2944]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
private def T7 : Cert := .fork 10 11 [.fork 2 10 [.fork 7 10 [.fork 3 11 [.fork 4 11 []]]]]
def k7 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 57, 2244, 2817]
theorem c7 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k7) : Colorable Q :=
  fixed_color (fastSound 22 k7 (candidates k7) T7 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,fun _ => c7,True.intro⟩
end EFLM29Three.B24N000
