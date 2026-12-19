module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B22N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0_0 : Cert := .fork 3 7 [.fork 3 6 [.fork 3 8 [.fork 1 6 [.fork 2 6 [.fork 4 12 [.fork 2 4 [.leaf 96526530538139143304471718411063530502009]]],.fork 2 6 [.fork 4 12 [.fork 1 4 [.leaf 96417087977967680772051045152121605024793]]]]],.fork 3 5 [.fork 1 6 [.fork 2 6 [.fork 2 7 [.leaf 196317481583758751479522841604767088995900277]],.fork 2 6 [.fork 1 7 [.leaf 196317451867020956490409842089511089014133494]]]]],.fork 3 6 [.fork 3 8 [.fork 1 6 [.fork 2 6 [.fork 5 12 [.fork 2 5 [.leaf 96526530538139143304455748412443134185825]]],.fork 2 6 [.fork 5 12 [.fork 1 5 [.leaf 96417087977967680772035075153501208708609]]]]],.fork 3 4 [.fork 1 6 [.fork 2 6 [.fork 1 7 [.leaf 195933800017789891235142478247617113445507710]],.fork 2 6 [.fork 2 7 [.leaf 195933829734528878715794084227183113656282344]]]]]]
private def T0_1 : Cert := .fork 3 6 [.fork 1 6 [.fork 2 6 [.fork 2 10 [.fork 1 10 [.fork 2 4 [.fork 2 5 [.leaf 6640024398923428908664364368683788132950],.leaf 1486668356388389270127396544344529605892167]]]],.fork 2 6 [.fork 1 10 [.fork 2 10 [.fork 1 4 [.fork 1 5 [.leaf 6640024398923428908664364648260807203598],.leaf 1486668356388063474038972315769612486520683]]]]],.fork 1 6 [.fork 2 6 [.fork 2 10 [.fork 1 10 [.fork 2 4 [.fork 2 5 [.leaf 6490375498115381179378153986305342693259],.leaf 1484722782935195619150746641853046728460335]]]],.fork 2 6 [.fork 1 10 [.fork 2 10 [.fork 1 4 [.fork 1 5 [.leaf 6490375498115381179378153706728319509827],.leaf 1484722782929806975744291151451005508240515]]]]]]
private def T0_2 : Cert := .fork 3 6 [.fork 1 6 [.fork 2 6 [.fork 2 10 [.fork 1 10 [.fork 2 4 [.fork 2 5 [.leaf 6638389521641791343009086904589700310374],.leaf 1483076531000631538382751955729818659692695]]]],.fork 2 6 [.fork 1 10 [.fork 2 10 [.fork 1 4 [.fork 1 5 [.leaf 6638389521641791343009087184166719381022],.leaf 1483076531000305742294327727154901540321211]]]]],.fork 1 6 [.fork 2 6 [.fork 2 10 [.fork 1 10 [.fork 2 4 [.fork 2 5 [.leaf 6488740620833743613722876522211254870683],.leaf 1482926870241316753278424347545691255360599]]]],.fork 2 6 [.fork 1 10 [.fork 2 10 [.fork 1 4 [.fork 1 5 [.leaf 6488740620833743613722876242634231687251],.leaf 1482926870235928109871968857143650035140779]]]]]]
private def T0_3 : Cert := .fork 3 7 [.fork 3 6 [.fork 3 8 [.fork 1 6 [.fork 2 6 [.fork 4 11 [.fork 2 4 [.leaf 96526530537631081783401307611109317244113]]],.fork 2 6 [.fork 4 11 [.fork 1 4 [.leaf 96417073467222577480048187659836746257137]]]]],.fork 3 5 [.fork 1 6 [.fork 2 6 [.fork 2 7 [.leaf 196313889758373198353984025228696558067782405]],.fork 2 6 [.fork 1 7 [.leaf 196313860136038904327124115499788491690508210]]]]],.fork 3 6 [.fork 3 8 [.fork 1 6 [.fork 2 6 [.fork 5 11 [.fork 2 5 [.leaf 96526530537631081783385337612488920927929]]],.fork 2 6 [.fork 5 11 [.fork 1 5 [.leaf 96417073467222577480032217661216349940953]]]]],.fork 3 4 [.fork 1 6 [.fork 2 6 [.fork 1 7 [.leaf 195887106382140435891410866690319274427391358]],.fork 2 6 [.fork 2 7 [.leaf 195887136004490232308272667826778654969221244]]]]]]
private def T0 : Cert := .fork 0 6 [.fork 0 7 [.fork 3 9 [.fork 9 10 [T0_0],.fork 9 10 [T0_1]]],.fork 0 7 [.fork 3 9 [.fork 9 10 [T0_2],.fork 9 10 [T0_3]]]]
def k0 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 15, 561, 960]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 0 6 [.fork 0 7 [.fork 1 7 [.fork 2 7 [.fork 3 7 [.fork 3 11 [.fork 1 11 [.fork 2 11 []]]]],.fork 2 7 [.fork 3 7 [.fork 3 11 [.fork 1 11 [.fork 2 11 []]]]]]],.fork 0 7 [.fork 1 6 [.fork 2 6 [.fork 3 6 [.fork 3 11 [.fork 1 11 [.fork 2 11 []]]]],.fork 2 6 [.fork 3 6 [.fork 3 11 [.fork 1 11 [.fork 2 11 []]]]]]]]
def k1 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 15, 2097, 2496]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2_0 : Cert := .fork 1 7 [.fork 1 6 [.fork 3 6 [.fork 4 6 [.fork 2 4 [.fork 2 10 [.fork 4 11 [.leaf 2279845571904183415410570498535502259613885009]]]],.fork 2 3 [.fork 2 6 [.fork 2 10 [.fork 3 11 [.leaf 2279845140793356251503829664545418815581680313]]]]],.fork 1 5 [.fork 1 10 [.fork 2 6 [.fork 4 6 [.fork 4 7 [.fork 3 7 [.fork 5 9 [.leaf 2081828493727710270575319016167057170619]]]],.fork 3 6 [.fork 3 7 [.fork 4 7 [.fork 5 9 [.leaf 2075022954274809122014742965685744579727]]]]]]]],.fork 1 6 [.fork 3 6 [.fork 4 6 [.fork 4 11 [.fork 4 5 [.fork 2 4 [.fork 3 7 [.fork 5 9 [.fork 8 9 [.leaf 551724610841136471481611161510810261502]]]]]]],.fork 4 6 [.fork 3 11 [.fork 3 5 [.fork 2 3 [.fork 4 7 [.fork 5 9 [.fork 8 9 [.leaf 551724610841136471497581160131612029642]]]]]]]],.fork 1 11 [.fork 1 2 [.fork 2 10 [.fork 8 10 [.fork 2 3 [.fork 2 4 [.fork 4 6 [.leaf 1162443296159115997527822309260624785272343]],.fork 2 4 [.fork 3 6 [.leaf 1161814151718596889192320493998376789695875]]]]]]]]]
private def T2_1 : Cert := .fork 1 6 [.fork 3 6 [.fork 4 6 [.fork 4 11 [.fork 1 11 [.fork 3 11 [.fork 2 4 [.fork 4 5 [.fork 3 7 [.leaf 169186332761325389422286659625012439105]],.fork 4 5 [.fork 1 7 [.leaf 94766783440416661490018265130775002039]]]]]]],.fork 4 6 [.fork 3 11 [.fork 1 11 [.fork 4 11 [.fork 2 3 [.fork 3 5 [.fork 4 7 [.leaf 169186332761325389422900890341355293313]],.fork 3 5 [.fork 1 7 [.leaf 94766783440416661489404034414837599787]]]]]]]],.fork 2 6 [.fork 4 6 [.fork 4 11 [.fork 1 11 [.fork 3 11 [.fork 2 4 [.fork 4 5 [.fork 1 7 [.leaf 169630167879532435952263424618010312130]],.fork 4 5 [.fork 3 7 [.leaf 94766788178399324371659419944618802711]]]]]]],.fork 3 6 [.fork 3 11 [.fork 1 11 [.fork 4 11 [.fork 2 3 [.fork 3 5 [.fork 1 7 [.leaf 169630167879532435950420732469503044878]],.fork 3 5 [.fork 4 7 [.leaf 94766788178399324371659419944618802711]]]]]]]]]
private def T2 : Cert := .fork 0 6 [.fork 0 7 [T2_0],.fork 0 7 [T2_1]]
def k2 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 27, 2085, 2496]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3 : Cert := .fork 0 2 [.fork 0 7 [.fork 2 10 [.fork 1 11 [.fork 3 11 [.fork 4 11 []]]]]]
def k3 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 27, 2145, 2436]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4 : Cert := .fork 0 6 [.fork 0 7 [.fork 1 10 [.fork 2 10 [.fork 9 10 [.fork 3 11 [.fork 4 11 []]]],.fork 2 10 [.fork 9 10 [.fork 3 11 [.fork 4 11 []]]]]],.fork 0 7 [.fork 1 10 [.fork 2 10 [.fork 9 10 [.fork 3 11 [.fork 4 11 []]]],.fork 2 10 [.fork 9 10 [.fork 3 11 [.fork 4 11 []]]]]]]
def k4 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 57, 2055, 2496]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5 : Cert := .fork 0 2 [.fork 0 7 [.fork 2 10 [.fork 2 3 [.fork 2 4 []]]]]
def k5 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 57, 2115, 2436]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 0 1 [.fork 0 2 []]
def k6 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 57, 2241, 2310]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
private def T7 : Cert := .fork 9 10 [.fork 10 11 []]
def k7 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 568, 2118, 2944]
theorem c7 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k7) : Colorable Q :=
  fixed_color (fastSound 22 k7 (candidates k7) T7 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,fun _ => c7,True.intro⟩
end EFLM29Three.B22N000
