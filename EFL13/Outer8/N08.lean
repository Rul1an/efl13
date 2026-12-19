module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named50 : namedShape [7, 25, 42, 76, 112] := by
  have exactFill : fill (sys [7, 25, 42, 76, 112]) = sys [7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(50,[7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192]),by decide +kernel,rfl⟩
theorem named51 : namedShape [7, 25, 42, 76, 146] := by
  have exactFill : fill (sys [7, 25, 42, 76, 146]) = sys [7, 25, 42, 76, 146, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named52 : namedShape [7, 25, 42, 76, 176] := by
  have exactFill : fill (sys [7, 25, 42, 76, 176]) = sys [7, 25, 42, 76, 176, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 80, 96, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named53 : namedShape [7, 25, 42, 84, 164] := by
  have exactFill : fill (sys [7, 25, 42, 84, 164]) = sys [7, 25, 42, 84, 164, 33, 65, 129, 18, 66, 130, 12, 72, 136, 48, 144, 96, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named54 : namedShape [7, 25, 42, 84, 224] := by
  have exactFill : fill (sys [7, 25, 42, 84, 224]) = sys [7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(54,[7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),by decide +kernel,rfl⟩
end EFLOuter8
