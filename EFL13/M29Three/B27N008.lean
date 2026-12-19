module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B27N008
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T8 : Cert := .fork 1 12 [.fork 2 11 [.fork 9 11 [.fork 0 12 [.fork 3 12 []]]]]
def k8 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 27, 4320, 4868]
theorem c8 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k8) : Colorable Q :=
  fixed_color (fastSound 22 k8 (candidates k8) T8 (by decide +kernel)) g sk
private def T9_0 : Cert := .fork 0 2 [.fork 0 1 [.fork 0 4 [.fork 1 5 [.fork 1 6 [.fork 7 12 []],.fork 1 6 [.fork 7 12 []]]],.fork 0 4 [.fork 1 5 [.fork 1 6 [.fork 2 6 [.leaf 15144758510877817967462964246981280604389574]],.fork 2 5 [.fork 1 6 [.leaf 3359564972220245873469105460085444123824790]]]]],.fork 0 1 [.fork 0 4 [.fork 1 5 [.fork 1 6 [.fork 8 12 []],.fork 1 6 [.fork 8 12 []]]],.fork 0 4 [.fork 1 5 [.fork 2 5 [.fork 1 6 [.leaf 3359564972220245873469313070067509275935182]],.fork 1 6 [.fork 2 6 [.leaf 15144758510877817967463171856963345756499966]]]]]]
private def T9_1 : Cert := .fork 0 1 [.fork 0 2 [.fork 0 4 [.fork 1 5 [.fork 1 6 [.leaf 149419602004881453785386136398465985154944493074],.fork 1 6 [.leaf 149419602350249279531321881032578195455299321335]]],.fork 0 4 [.fork 1 5 [.fork 2 5 [.fork 1 6 [.leaf 12090872292337967522877418240297221220508924]],.fork 1 6 [.fork 2 6 [.leaf 3195164131068310476994961457983132010559928]]]]],.fork 0 2 [.fork 0 4 [.fork 1 5 [.fork 1 6 [.leaf 648860151020848442682046141168614549646502027414],.fork 1 6 [.leaf 149412901768108304986819904758339895948456286467]]],.fork 0 4 [.fork 1 5 [.fork 2 5 [.fork 1 6 [.leaf 15196005340054526616122976512687931938118056]],.fork 1 6 [.fork 2 6 [.leaf 3213537699397994258612108653177635732745892]]]]]]
private def T9_2 : Cert := .fork 0 2 [.fork 2 5 [.fork 2 6 [.fork 1 8 [.fork 1 7 [.fork 1 9 [.fork 4 9 [.leaf 7688952271397412454958199898687810146864]],.fork 1 5 [.fork 4 9 [.leaf 478806346881278606840281656204258158658]]],.fork 1 6 [.fork 1 5 [.fork 4 9 [.leaf 451335519919281114274250730725548280138]]]]],.fork 2 6 [.fork 1 8 [.fork 1 7 [.fork 1 9 [.fork 4 9 [.leaf 7688952271397412454934244900757216700784]],.fork 1 6 [.fork 4 9 [.leaf 478806346881278606868906389695240502659]]],.fork 1 5 [.fork 1 6 [.fork 4 9 [.leaf 36892418381058530493663550154606769349]]]]]],.fork 2 5 [.fork 2 6 [.fork 1 7 [.fork 1 8 [.fork 1 9 [.fork 4 9 [.leaf 5743380186361974426271684590463369433560]],.fork 1 5 [.fork 4 9 [.leaf 479623785522097388318455504827813352398]]],.fork 1 6 [.fork 1 5 [.fork 4 9 [.leaf 451272640023833516944666480914649004510]]]]],.fork 2 6 [.fork 1 7 [.fork 1 8 [.fork 1 9 [.fork 4 9 [.leaf 5743380186361974426247729592532775302016]],.fork 1 6 [.fork 4 9 [.leaf 479623785522097388347080238318795696399]]],.fork 1 5 [.fork 1 6 [.fork 4 9 [.leaf 36829538485610933164079300343707493721]]]]]]]
private def T9_3 : Cert := .fork 0 1 [.fork 1 5 [.fork 1 6 [.fork 2 8 [.fork 2 7 [.fork 2 9 [.fork 4 9 [.leaf 7688952271397412454958199339530002296300]],.fork 2 5 [.fork 4 9 [.leaf 478806346881278606840281656202752194250]]],.fork 2 6 [.fork 2 5 [.fork 4 9 [.leaf 451335519919281114274250730727807226750]]]]],.fork 1 6 [.fork 2 8 [.fork 2 7 [.fork 2 9 [.fork 4 9 [.leaf 7688952271397412454934244341599408850220]],.fork 2 6 [.fork 4 9 [.leaf 478806346881278606868906389694487520455]]],.fork 2 5 [.fork 2 6 [.fork 4 9 [.leaf 36892418381058530493663550156865715961]]]]]],.fork 1 5 [.fork 1 6 [.fork 2 7 [.fork 2 8 [.fork 2 9 [.fork 4 9 [.leaf 5743380186361974426271685429189162967448]],.fork 2 5 [.fork 4 9 [.leaf 479623785522097388318455504826307387990]]],.fork 2 6 [.fork 2 5 [.fork 4 9 [.leaf 451272640023833516944666480916907951122]]]]],.fork 1 6 [.fork 2 7 [.fork 2 8 [.fork 2 9 [.fork 4 9 [.leaf 5743380186361974426247730431258568835904]],.fork 2 6 [.fork 4 9 [.leaf 479623785522097388347080238318042714195]]],.fork 2 5 [.fork 2 6 [.fork 4 9 [.leaf 36829538485610933164079300345966440333]]]]]]]
private def T9 : Cert := .fork 3 10 [.fork 10 11 [.fork 1 11 [.fork 2 11 [T9_0],.fork 2 11 [T9_1]],.fork 1 11 [.fork 2 11 [T9_2],.fork 0 11 [T9_3]]]]
def k9 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 30, 105, 904]
theorem c9 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k9) : Colorable Q :=
  fixed_color (fastSound 22 k9 (candidates k9) T9 (by decide +kernel)) g sk
private def T10 : Cert := .fork 3 10 [.fork 4 10 []]
def k10 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 30, 1121, 1920]
theorem c10 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k10) : Colorable Q :=
  fixed_color (fastSound 22 k10 (candidates k10) T10 (by decide +kernel)) g sk
private def T11 : Cert := .fork 1 12 [.fork 2 12 []]
def k11 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 30, 4193, 4992]
theorem c11 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k11) : Colorable Q :=
  fixed_color (fastSound 22 k11 (candidates k11) T11 (by decide +kernel)) g sk
private def T12 : Cert := .fork 3 12 [.fork 4 12 []]
def k12 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 57, 4166, 4992]
theorem c12 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k12) : Colorable Q :=
  fixed_color (fastSound 22 k12 (candidates k12) T12 (by decide +kernel)) g sk
private def T13 : Cert := .fork 3 12 [.fork 4 12 []]
def k13 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 57, 4290, 4868]
theorem c13 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k13) : Colorable Q :=
  fixed_color (fastSound 22 k13 (candidates k13) T13 (by decide +kernel)) g sk
private def T14 : Cert := .fork 1 11 [.fork 2 11 []]
def k14 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 57, 4544, 4614]
theorem c14 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k14) : Colorable Q :=
  fixed_color (fastSound 22 k14 (candidates k14) T14 (by decide +kernel)) g sk
private def T15 : Cert := .fork 1 12 [.fork 0 11 [.fork 2 11 [.fork 1 9 [.fork 3 9 [.fork 4 9 []]]]]]
def k15 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 58, 4165, 4992]
theorem c15 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k15) : Colorable Q :=
  fixed_color (fastSound 22 k15 (candidates k15) T15 (by decide +kernel)) g sk
def models : List (List Nat) := [k8,k9,k10,k11,k12,k13,k14,k15]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c8,fun _ => c9,fun _ => c10,fun _ => c11,fun _ => c12,fun _ => c13,fun _ => c14,fun _ => c15,True.intro⟩
end EFLM29Three.B27N008
