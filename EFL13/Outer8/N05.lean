module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named35 : namedShape [7, 120] := by
  have exactFill : fill (sys [7, 120]) = sys [7, 120, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 136, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named36 : namedShape [15] := by
  have exactFill : fill (sys [15]) = sys [15, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named37 : namedShape [7, 25, 42, 76, 112, 146, 164, 193] := by
  have exactFill : fill (sys [7, 25, 42, 76, 112, 146, 164, 193]) = sys [7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136]),by decide +kernel,rfl⟩
theorem named38 : namedShape [7, 25, 42, 52, 76, 82, 97] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 82, 97]) = sys [7, 25, 42, 52, 76, 82, 97, 129, 130, 132, 136, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(38,[7, 25, 42, 52, 76, 82, 97, 129, 130, 132, 136, 144, 160, 192]),by decide +kernel,rfl⟩
theorem named39 : namedShape [7, 25, 42, 52, 76, 82, 161] := by
  have exactFill : fill (sys [7, 25, 42, 52, 76, 82, 161]) = sys [7, 25, 42, 52, 76, 82, 161, 65, 130, 132, 136, 144, 96, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(39,[7, 25, 42, 52, 76, 82, 161, 65, 130, 132, 136, 144, 96, 192]),by decide +kernel,rfl⟩
end EFLOuter8
