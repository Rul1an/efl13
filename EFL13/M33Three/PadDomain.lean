module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.PadDomain
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 640, 768, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1538, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 2688, 2816, 3072, 3200, 3328, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 4736, 4864, 5120, 5248, 5376, 6144]
def colours : List (List Nat) := [[74, 76, 104, 272, 640, 1025, 6144], [25, 73, 81, 88, 258, 544, 2176, 3200, 4100], [21, 49, 130, 768, 2056, 5120], [35, 41, 42, 1028, 2112, 4608, 4736, 4864], [22, 70, 82, 84, 288, 1152, 2049, 4104], [38, 136, 513, 1088, 2064, 4352], [7, 13, 14, 144, 576, 1280, 2080, 5376], [160, 320, 520, 1040, 2052, 4098], [67, 132, 1056, 2304, 2816, 4112], [37, 69, 97, 100, 264, 528, 2050, 4224, 5248], [50, 98, 112, 260, 1032, 2560, 2688, 4097], [28, 44, 52, 56, 385, 1538, 4160], [11, 19, 26, 192, 516, 3072, 3328, 4128]]
theorem checked : leafOK active colours = true := by decide +kernel
theorem colour {Q : Family} (lin : EFL13Geometry.Linear Q)
    (covers : ∀ L ∈ Q, EFLMask.mask L ∈ active) : Colorable Q := by
  have inc : ∀ a, encoded Q a → a ∈ active := by
    rintro a ⟨L,hL,rfl⟩
    exact covers L hL
  obtain ⟨c,hc⟩ := subtype_pullback (leaf_sound (encoded_linear lin) inc checked)
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,Finset.mem_inter.mpr ⟨xa,xb⟩⟩⟩
def Positioned (Q : Family) :=
  ∃ σ : Equiv.Perm (Fin 13), ∀ L ∈ Q, EFLMask.mask (L.map σ.toEmbedding) ∈ active
theorem transport {Q : Family} (lin : EFL13Geometry.Linear Q) (hit : Positioned Q) : Colorable Q := by
  obtain ⟨σ,inc⟩ := hit
  apply colorable_of_permFamily σ
  refine colour ?_ ?_
  · intro A ha B hb ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact lin _ hx _ hy (fun eq => ne (eq ▸ rfl))
  · intro L hl
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    exact inc X hx
example : leafOK active colours.tail = false := by decide +kernel
example : leafOK active ([3,5] :: colours.tail) = false := by decide +kernel
end EFL13M33Three.Outside.PadDomain
