module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named65 : namedShape [7, 25] := by
  have exactFill : fill (sys [7, 25]) = sys [7, 25, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named66 : namedShape [7, 56] := by
  have exactFill : fill (sys [7, 56]) = sys [7, 56, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named67 : namedShape [7] := by
  have exactFill : fill (sys [7]) = sys [7, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named68 : namedShape [] := by
  have exactFill : fill (sys []) = sys [3, 5, 9, 17, 33, 65, 129, 6, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
end EFLOuter8
