module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named15 : namedShape [7, 25, 106, 180] := by
  have exactFill : fill (sys [7, 25, 106, 180]) = sys [7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192]),by decide +kernel,rfl⟩
theorem named16 : namedShape [7, 25, 42, 52, 204] := by
  have exactFill : fill (sys [7, 25, 42, 52, 204]) = sys [7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(16,[7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160]),by decide +kernel,rfl⟩
theorem named17 : namedShape [7, 25, 42, 76, 180] := by
  have exactFill : fill (sys [7, 25, 42, 76, 180]) = sys [7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(17,[7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192]),by decide +kernel,rfl⟩
theorem named18 : namedShape [7, 25, 42, 76, 240] := by
  have exactFill : fill (sys [7, 25, 42, 76, 240]) = sys [7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136]),by decide +kernel,rfl⟩
theorem named19 : namedShape [7, 25, 42, 84, 225] := by
  have exactFill : fill (sys [7, 25, 42, 84, 225]) = sys [7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(19,[7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),by decide +kernel,rfl⟩
end EFLOuter8
