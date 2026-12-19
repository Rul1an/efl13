module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named20 : namedShape [7, 25, 42, 116, 193] := by
  have exactFill : fill (sys [7, 25, 42, 116, 193]) = sys [7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(20,[7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160]),by decide +kernel,rfl⟩
theorem named21 : namedShape [7, 25, 98, 168, 212] := by
  have exactFill : fill (sys [7, 25, 98, 168, 212]) = sys [7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48]),by decide +kernel,rfl⟩
theorem named22 : namedShape [7, 57, 202] := by
  have exactFill : fill (sys [7, 57, 202]) = sys [7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160]),by decide +kernel,rfl⟩
theorem named23 : namedShape [7, 25, 42, 116] := by
  have exactFill : fill (sys [7, 25, 42, 116]) = sys [7, 25, 42, 116, 33, 65, 129, 18, 66, 130, 12, 132, 72, 136, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(23,[7, 25, 42, 116, 33, 65, 129, 18, 66, 130, 12, 132, 72, 136, 144, 160, 192]),by decide +kernel,rfl⟩
theorem named24 : namedShape [7, 25, 42, 204] := by
  have exactFill : fill (sys [7, 25, 42, 204]) = sys [7, 25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
