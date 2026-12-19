module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named55 : namedShape [7, 25, 42, 52] := by
  have exactFill : fill (sys [7, 25, 42, 52]) = sys [7, 25, 42, 52, 33, 65, 129, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named56 : namedShape [7, 25, 42, 76] := by
  have exactFill : fill (sys [7, 25, 42, 76]) = sys [7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named57 : namedShape [7, 25, 42, 84] := by
  have exactFill : fill (sys [7, 25, 42, 84]) = sys [7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named58 : namedShape [7, 25, 42, 193] := by
  have exactFill : fill (sys [7, 25, 42, 193]) = sys [7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named59 : namedShape [7, 25, 42, 196] := by
  have exactFill : fill (sys [7, 25, 42, 196]) = sys [7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
