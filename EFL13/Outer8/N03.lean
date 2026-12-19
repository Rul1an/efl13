module
public import EFL13.Outer8.LowBase
@[expose] public section
namespace EFLOuter8
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem named25 : namedShape [7, 25, 42, 212] := by
  have exactFill : fill (sys [7, 25, 42, 212]) = sys [7, 25, 42, 212, 33, 65, 129, 18, 66, 130, 12, 36, 72, 136, 48, 96, 160] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(25,[7, 25, 42, 212, 33, 65, 129, 18, 66, 130, 12, 36, 72, 136, 48, 96, 160]),by decide +kernel,rfl⟩
theorem named26 : namedShape [7, 25, 97, 170] := by
  have exactFill : fill (sys [7, 25, 97, 170]) = sys [7, 25, 97, 170, 129, 18, 66, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named27 : namedShape [7, 25, 98, 172] := by
  have exactFill : fill (sys [7, 25, 98, 172]) = sys [7, 25, 98, 172, 33, 65, 129, 10, 18, 130, 20, 68, 72, 48, 80, 144, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inl (by decide +kernel)
theorem named28 : namedShape [15, 113] := by
  have exactFill : fill (sys [15, 113]) = sys [15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192]),by decide +kernel,rfl⟩
theorem named29 : namedShape [15, 240] := by
  have exactFill : fill (sys [15, 240]) = sys [15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136] := by decide +kernel
  unfold namedShape
  rw [exactFill]
  exact .inr ⟨(29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136]),by decide +kernel,rfl⟩
end EFLOuter8
