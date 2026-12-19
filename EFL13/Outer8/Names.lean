module
public import EFL13.Outer8.N00
public import EFL13.Outer8.N01
public import EFL13.Outer8.N02
public import EFL13.Outer8.N03
public import EFL13.Outer8.N04
public import EFL13.Outer8.N05
public import EFL13.Outer8.N06
public import EFL13.Outer8.N07
public import EFL13.Outer8.N08
public import EFL13.Outer8.N09
public import EFL13.Outer8.N10
public import EFL13.Outer8.N11
@[expose] public section
namespace EFLOuter8
theorem named : ∀ r ∈ atlas, namedShape r := by
  simp only [atlas,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨named10,named11,named12,named13,named14,named15,named16,named17,named18,named19,named20,named21,named22,named23,named24,named25,named26,named27,named28,named29,named30,named31,named32,named33,named34,named35,named36,named37,named38,named39,named40,named41,named42,named43,named44,named45,named46,named47,named48,named49,named50,named51,named52,named53,named54,named55,named56,named57,named58,named59,named60,named61,named62,named63,named64,named65,named66,named67,named68,True.intro⟩
theorem count_low : lowSpaces.length = 29 ∧ (lowSpaces.map Prod.fst).Nodup := by decide +kernel
end EFLOuter8
