module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named40 : namedShape [7, 25, 42, 52, 76, 146, 193] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 146, 193]) = sys [7, 25, 42, 52, 76, 146, 193, 33, 66, 132, 136, 80, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(40,[7, 25, 42, 52, 76, 146, 193, 33, 66, 132, 136, 80, 96, 160]),by decide +kernel,rfl⟩
theorem named41 : namedShape [7, 25, 42, 76, 112, 146, 164] := by
  have exactFill : fill (sys [7, 25, 42, 76, 112, 146, 164]) = sys [7, 25, 42, 76, 112, 146, 164, 33, 65, 129, 66, 20, 136, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(41,[7, 25, 42, 76, 112, 146, 164, 33, 65, 129, 66, 20, 136, 192]),by decide +kernel,rfl⟩
theorem named42 : namedShape [7, 25, 42, 52, 76, 82] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 82]) = sys [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(42,[7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192]),by decide +kernel,rfl⟩
theorem named43 : namedShape [7, 25, 42, 52, 76, 146] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 146]) = sys [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named44 : namedShape [7, 25, 42, 52, 76, 193] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 193]) = sys [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(44,[7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160]),by decide +kernel,rfl⟩
end EFLOuter8
