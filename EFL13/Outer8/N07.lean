module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named45 : namedShape [7, 25, 42, 76, 112, 146] := by
  have exactFill : fill (sys [7, 25, 42, 76, 112, 146]) = sys [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(45,[7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192]),by decide +kernel,rfl⟩
theorem named46 : namedShape [7, 25, 42, 76, 146, 224] := by
  have exactFill : fill (sys [7, 25, 42, 76, 146, 224]) = sys [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(46,[7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80]),by decide +kernel,rfl⟩
theorem named47 : namedShape [7, 25, 42, 84, 164, 200] := by
  have exactFill : fill (sys [7, 25, 42, 84, 164, 200]) = sys [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(47,[7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96]),by decide +kernel,rfl⟩
theorem named48 : namedShape [7, 25, 42, 52, 76] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76]) = sys [7, 25, 42, 52, 76, 33, 65, 129, 18, 66, 130, 132, 136, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named49 : namedShape [7, 25, 42, 52, 193] := by
  have exactFill : fill (sys [7, 25, 42, 52, 193]) = sys [7, 25, 42, 52, 193, 33, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
