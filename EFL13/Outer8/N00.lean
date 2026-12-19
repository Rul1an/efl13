module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named10 : namedShape [7, 25, 42, 52, 76, 82, 225] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 82, 225]) = sys [7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]),by decide +kernel,rfl⟩
theorem named11 : namedShape [7, 25, 42, 52, 76, 146, 225] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 146, 225]) = sys [7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]),by decide +kernel,rfl⟩
theorem named12 : namedShape [7, 25, 97, 170, 212] := by
  have exactFill : fill (sys [7, 25, 97, 170, 212]) = sys [7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48]),by decide +kernel,rfl⟩
theorem named13 : namedShape [7, 25, 42, 52, 76, 210] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 210]) = sys [7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(13,[7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160]),by decide +kernel,rfl⟩
theorem named14 : namedShape [7, 25, 42, 76, 146, 225] := by
  have exactFill : fill (sys [7, 25, 42, 76, 146, 225]) = sys [7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80]),by decide +kernel,rfl⟩
end EFLOuter8
