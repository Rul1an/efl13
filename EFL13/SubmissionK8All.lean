module
public import EFL13.SubmissionK8Third
public import EFL13.K8Fourth.P1_2All
public import EFL13.K8Fourth.P1_132All
public import EFL13.K8Fourth.P1_8192All
public import EFL13.K8Fourth.P1_8200All
public import EFL13.K8Fourth.P1_8720All
public import EFL13.K8Fourth.P1_294912All
public import EFL13.K8Fourth.P1_294944All
public import EFL13.K8Fourth.P1_5373952All
public import EFL13.K8Fourth.P132_258All
public import EFL13.K8Fourth.P132_264All
public import EFL13.K8Fourth.P132_528All
public import EFL13.K8Fourth.P132_8720All
public import EFL13.K8Fourth.P132_17408All
public import EFL13.K8Fourth.P132_17440All
public import EFL13.K8Fourth.P132_4194305All
public import EFL13.K8Fourth.P132_4194336All
public import EFL13.K8Fourth.P132_4194562All
public import EFL13.K8Fourth.P132_4194592All
public import EFL13.K8Fourth.P132_4196416All
public import EFL13.K8Fourth.P132_4263936All
public import EFL13.K8Fourth.P132_50331648All
public import EFL13.K8Fourth.P132_50331649All
public import EFL13.K8Fourth.P8720_16672All
public import EFL13.K8Fourth.P8720_17412All
public import EFL13.K8Fourth.P8720_17440All
public import EFL13.K8Fourth.P8720_18496All
public import EFL13.K8Fourth.P8720_331776All
public import EFL13.K8Fourth.P8720_1179649All
public import EFL13.K8Fourth.P8720_134217860All
public import EFL13.K8Fourth.P8720_134218760All
@[expose] public section
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Third EFLK8Fourth

theorem thirteen_outside_one_unused_k8
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_k8_fourth_subtrees _ remaining
  intro r s hs t
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact P1_2.coversThird t
  · exact P1_132.coversThird t
  · exact P1_8192.coversThird t
  · exact P1_8200.coversThird t
  · exact P1_8720.coversThird t
  · exact P1_294912.coversThird t
  · exact P1_294944.coversThird t
  · exact P1_5373952.coversThird t
  · exact P132_258.coversThird t
  · exact P132_264.coversThird t
  · exact P132_528.coversThird t
  · exact P132_8720.coversThird t
  · exact P132_17408.coversThird t
  · exact P132_17440.coversThird t
  · exact P132_4194305.coversThird t
  · exact P132_4194336.coversThird t
  · exact P132_4194562.coversThird t
  · exact P132_4194592.coversThird t
  · exact P132_4196416.coversThird t
  · exact P132_4263936.coversThird t
  · exact P132_50331648.coversThird t
  · exact P132_50331649.coversThird t
  · exact P8720_16672.coversThird t
  · exact P8720_17412.coversThird t
  · exact P8720_17440.coversThird t
  · exact P8720_18496.coversThird t
  · exact P8720_331776.coversThird t
  · exact P8720_1179649.coversThird t
  · exact P8720_134217860.coversThird t
  · exact P8720_134218760.coversThird t
end Erdos19
