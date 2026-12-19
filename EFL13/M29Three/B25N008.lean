module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B25N008
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T8_0 : Cert := .fork 0 11 [.fork 7 11 [.fork 5 9 [.fork 3 9 [.fork 0 1 [.fork 0 2 [.fork 0 3 [.fork 6 8 [.leaf 628106632241182742846852442755240234981]]],.fork 0 3 [.fork 0 2 [.fork 6 8 [.leaf 556731363012954228457984108768787870989]]]]],.fork 0 9 [.fork 0 1 [.fork 0 2 [.fork 0 3 [.fork 5 8 [.leaf 628106574999584702454845629979029556633]]],.fork 0 3 [.fork 0 2 [.fork 5 8 [.leaf 556731363014457369571891936120881452929]]]]]]],.fork 4 11 [.fork 5 9 [.fork 6 9 [.fork 3 4 [.leaf 25863167070945598164686526100034940220328373354,.fork 1 6 [.leaf 20896228170469754407656337800725147646658653]]],.fork 3 9 [.fork 3 4 [.leaf 25863126646970295656721874279978937302340439630,.fork 1 5 [.leaf 20895909369399835082353563609072529873983201]]]]]]
private def T8_1 : Cert := .fork 0 11 [.fork 7 11 [.fork 5 8 [.fork 3 8 [.fork 0 1 [.fork 0 2 [.fork 0 3 [.fork 6 9 [.leaf 481886986671336358699869593289235163605]]],.fork 0 3 [.fork 0 2 [.fork 6 9 [.leaf 628129185090057368465298668998794728253]]]]],.fork 0 8 [.fork 0 1 [.fork 0 2 [.fork 0 3 [.fork 5 9 [.leaf 481887043912934399818511343293475486469]]],.fork 0 3 [.fork 0 2 [.fork 5 9 [.leaf 628129185091059462402830565856754909577]]]]]]],.fork 4 11 [.fork 5 8 [.fork 6 8 [.fork 3 4 [.leaf 21168549642404824765708246678342078635356745893,.fork 2 6 [.leaf 20497099068394301678169580725329360209815903]]],.fork 3 8 [.fork 3 4 [.leaf 21168551436902154084020004473305415508504563537,.fork 2 5 [.leaf 20497098891846902921450217539685623780847315]]]]]]
private def T8 : Cert := .fork 1 10 [.fork 10 11 [.fork 2 10 [T8_0]],.fork 2 10 [.fork 9 10 [T8_1]]]
def k8 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2062, 4880, 6240]
theorem c8 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k8) : Colorable Q :=
  fixed_color (fastSound 22 k8 (candidates k8) T8 (by decide +kernel)) g sk
private def T9 : Cert := .fork 8 10 [.fork 10 11 []]
def k9 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2074, 4196, 6912]
theorem c9 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k9) : Colorable Q :=
  fixed_color (fastSound 22 k9 (candidates k9) T9 (by decide +kernel)) g sk
def models : List (List Nat) := [k8,k9]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c8,fun _ => c9,True.intro⟩
end EFLM29Three.B25N008
