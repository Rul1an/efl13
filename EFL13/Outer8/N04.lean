module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named30 : namedShape [7, 25, 106] := by
  have exactFill : fill (sys [7, 25, 106]) = sys [7, 25, 106, 33, 65, 129, 18, 130, 12, 20, 36, 68, 132, 136, 48, 80, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named31 : namedShape [7, 25, 225] := by
  have exactFill : fill (sys [7, 25, 225]) = sys [7, 25, 225, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named32 : namedShape [7, 25, 226] := by
  have exactFill : fill (sys [7, 25, 226]) = sys [7, 25, 226, 33, 65, 129, 10, 18, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named33 : namedShape [7, 56, 201] := by
  have exactFill : fill (sys [7, 56, 201]) = sys [7, 56, 201, 17, 33, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named34 : namedShape [7, 57] := by
  have exactFill : fill (sys [7, 57]) = sys [7, 57, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
