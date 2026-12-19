module
public import EFL13.M33Three.FiveFlexF55
public import EFL13.M33Three.FiveFlexF56
public import EFL13.M33Three.FiveFlexF57
public import EFL13.M33Three.FiveFlexF58
public import EFL13.M33Three.FiveFlexF59
public import EFL13.M33Three.FiveFlexF60
public import EFL13.M33Three.FiveFlexF61
public import EFL13.M33Three.FiveFlexF62
public import EFL13.M33Three.FiveFlexF63
public import EFL13.M33Three.FiveFlexF64
public import EFL13.M33Three.FiveFlexF65
public import EFL13.M33Three.FiveFlexD55
public import EFL13.M33Three.FiveFlexD56
public import EFL13.M33Three.FiveFlexD57
public import EFL13.M33Three.FiveFlexD58
public import EFL13.M33Three.FiveFlexD59
public import EFL13.M33Three.FiveFlexD60
public import EFL13.M33Three.FiveFlexD61
public import EFL13.M33Three.FiveFlexD62
public import EFL13.M33Three.FiveFlexD63
public import EFL13.M33Three.FiveFlexD64
public import EFL13.M33Three.FiveFlexD65
public import EFL13.M33Three.FiveFlexRoute

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLOuter8 EFL13Completion LL
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem deck : Deck := by
  intro n m lo hi
  have key : ∀ r ∈ allSpaces, 55 ≤ r.1 → r.1 ≤ 65 →
      r.2 = [7, 25, 42, 52, 33, 65, 129, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192] ∨
      r.2 = [7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] ∨
      r.2 = [7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] ∨
      r.2 = [7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144] ∨
      r.2 = [7, 25, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  rcases key n m lo hi with e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact Or.inr ⟨by decide +kernel,F55.result,D55.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F56.result,D56.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F57.result,D57.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F58.result,D58.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F59.result,D59.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F60.result,D60.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F61.result,D61.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F62.result,D62.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F63.result,D63.result⟩
  · rw [e]; exact Or.inr ⟨by decide +kernel,F64.result,D64.result⟩
  · rw [e]; exact Or.inl ⟨by decide +kernel,F65.result,D65.result⟩

variable {F : Finset Line} {L : Line}
theorem smallOutside (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (hit : Hit F L) (lo : 3 ≤ (light F L).card) : Colorable F :=
  lightCase deck S many hit lo

theorem fromEleven (base : Last11) (S : Sparse F L)
    (many : 8 ≤ EFL13Geometry.count F 3) : Colorable F ∨ ApartSmall F L :=
  reduceSmall deck base S many

end EFL13M33Three.Vacancy.Flex
