module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named60 : namedShape [7, 25, 98, 168] := by
  have exactFill : fill (sys [7, 25, 98, 168]) = sys [7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named61 : namedShape [7, 25, 42] := by
  have exactFill : fill (sys [7, 25, 42]) = sys [7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named62 : namedShape [7, 25, 97] := by
  have exactFill : fill (sys [7, 25, 97]) = sys [7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named63 : namedShape [7, 25, 98] := by
  have exactFill : fill (sys [7, 25, 98]) = sys [7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named64 : namedShape [7, 25, 224] := by
  have exactFill : fill (sys [7, 25, 224]) = sys [7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
