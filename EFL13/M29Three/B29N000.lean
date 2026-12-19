module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B29N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 0 12 [.fork 2 12 [.fork 1 12 [.fork 0 4 [.fork 1 4 [.fork 2 4 [.fork 3 4 [.leaf 147157781253623672700009136911479967221915]]],.fork 0 5 [.fork 0 6 []]]]],.fork 1 12 [.fork 2 12 [.fork 0 4 [.fork 1 4 [.fork 2 4 [.fork 3 4 [.leaf 147157781253623672796495876658658515720477]]],.fork 0 5 [.fork 0 6 []]]]]]
def k0 : List Nat := [513, 1026, 2052, 4104, 4112, 4128, 4160, 4224, 4352, 15, 240, 3840]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 0 12 [.fork 2 12 [.fork 9 10 [.fork 7 9 [.fork 8 9 []]]],.fork 1 12 [.fork 9 11 [.fork 7 9 [.fork 8 9 []]]]]
def k1 : List Nat := [513, 1026, 2052, 4104, 4112, 4128, 4160, 4224, 4352, 15, 624, 3456]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2_0 : Cert := .fork 0 12 [.fork 9 12 [.fork 0 2 [.fork 2 3 [.fork 2 4 [.leaf 364080169477987301069349158418698463207633782424531],.fork 2 4 [.fork 5 10 [.leaf 46060437885698965619896979813375002930436056179]]],.fork 2 3 [.fork 2 4 [.leaf 1230391090615673525001608801424930135630218428540143],.fork 2 4 [.fork 5 10 [.leaf 46056494963474003143012528301355152956760531128]]]]],.fork 9 12 [.fork 0 2 [.fork 2 3 [.fork 2 4 [.fork 0 5 [.leaf 7787460753631443069697049983838031725878652172612,.fork 0 6 [.leaf 204479369936925069962340890282266265404695004895]]],.fork 2 4 [.leaf 90273456991761459514346673288408385486999791639336594]],.fork 2 3 [.fork 2 4 [.fork 0 5 [.leaf 7618347526734207542162085106380057559044005173548,.fork 0 6 [.leaf 217482172941400711889736934842317449610406311351]]],.fork 2 4 [.fork 0 5 [.leaf 947200274037834153333286474257495243407442539411,.leaf 55291756118430303652192308141390239382582689506544]]],.fork 2 3 [.fork 2 4 [.fork 0 5 [.leaf 649982972406961278129586015453249950992531630906,.leaf 320252160357699234868924727228065930479201310685]],.fork 2 4 [.leaf 8435455249758179550684047976124574269454676208758836]]]]]
private def T2 : Cert := .fork 1 2 [.fork 2 3 [.fork 2 4 [.fork 0 2 [.fork 10 12 [.fork 1 12 [.leaf 1295434597630654119901246588526826238009201826828466]]]],.fork 2 4 [.fork 0 2 [.fork 10 12 [.fork 1 12 [.leaf 774653821328253497450899506416459340430690260966318]]]]],.fork 2 3 [.fork 2 4 [.fork 0 2 [.fork 10 12 [.fork 1 12 [.leaf 1295434597625560386876074244889991857175940264537378]]]],.fork 2 4 [.fork 0 2 [.fork 10 12 [.fork 1 12 [.leaf 720637332355493779854723315666035067700300930663878]]]]],T2_0]
def k2 : List Nat := [513, 1026, 2052, 4104, 4112, 4128, 4160, 4224, 4352, 27, 612, 3456]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,True.intro⟩
end EFLM29Three.B29N000
