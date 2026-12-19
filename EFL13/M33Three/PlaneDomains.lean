module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.PlaneDom0
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 640, 768, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1538, 2049, 2050, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 2688, 2816, 3072, 3200, 3328, 4097, 4098, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 4736, 4864, 5120, 5248, 5376, 6148]
def colours : List (List Nat) := [[14, 38, 44, 272, 1025, 2112, 4608, 4736], [74, 385, 544, 1028, 4112], [19, 67, 81, 264, 2176, 2688, 3200, 4128], [11, 35, 41, 42, 260, 576, 2064, 4224, 5248], [28, 76, 84, 88, 1538, 2080, 4352], [22, 70, 82, 160, 520, 1280, 2049, 5376], [136, 320, 516, 1056, 2050, 4097], [7, 13, 192, 288, 528, 5120], [21, 37, 49, 52, 130, 768, 1088, 2056, 4864], [73, 104, 258, 640, 1040, 6148], [50, 98, 112, 513, 1152, 2304, 4104], [69, 97, 100, 144, 1032, 2560, 2816, 4098], [25, 26, 56, 132, 3072, 3328, 4160]]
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
end EFL13M33Three.Outside.PlaneDom0
namespace EFL13M33Three.Outside.PlaneDom1
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 642, 768, 1025, 1026, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 1792, 2049, 2050, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 2816, 3076, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 4864, 5120, 5248, 5376, 5632, 6144, 6272, 6400, 6656]
def colours : List (List Nat) := [[25, 41, 49, 320, 642, 3076], [160, 260, 513, 1088, 2064, 4098], [385, 528, 1032, 2050, 4160], [38, 50, 52, 192, 768, 1792, 2056, 4097], [70, 82, 84, 264, 544, 2049, 4224, 5248], [37, 44, 100, 272, 1026, 4608, 6656], [19, 81, 132, 1056, 2560, 2816, 4104], [14, 22, 26, 28, 288, 576, 1025, 6144, 6272], [21, 136, 258, 1536, 2112, 4128], [35, 67, 97, 98, 520, 1040, 2304, 4100], [11, 42, 74, 516, 1280, 2176, 4112], [7, 56, 88, 104, 112, 1152, 4352, 4864, 6400], [13, 69, 73, 76, 144, 2080, 5120, 5376, 5632]]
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
end EFL13M33Three.Outside.PlaneDom1
namespace EFL13M33Three.Outside.PlaneDom2
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 130, 132, 136, 144, 160, 192, 260, 264, 272, 288, 320, 385, 513, 520, 528, 544, 576, 640, 770, 1025, 1026, 1032, 1040, 1056, 1088, 1152, 1280, 1540, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 2688, 3072, 3200, 3328, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 4736, 5120, 5248, 5376, 6144, 6272, 6400, 6656, 7168]
def colours : List (List Nat) := [[13, 770, 1152, 2112, 4112], [56, 88, 104, 112, 385, 1026, 2052, 4608], [26, 74, 82, 260, 1056, 2176, 2688, 4097], [192, 288, 528, 1025, 2056, 4098], [28, 76, 84, 160, 513, 2050, 5120, 5376], [97, 98, 100, 136, 1040, 6144, 6400, 6656], [19, 22, 50, 264, 576, 3200, 5248, 6272, 7168], [132, 520, 1280, 2080, 4160], [25, 73, 81, 1540, 2304, 4128], [14, 38, 42, 44, 272, 1088, 2049, 4224, 4736], [11, 35, 41, 320, 640, 2064, 4100], [21, 37, 49, 52, 130, 1032, 2560, 4352], [7, 67, 69, 70, 144, 544, 3072, 3328, 4104]]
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
end EFL13M33Three.Outside.PlaneDom2
namespace EFL13M33Three.Outside.PlaneDom3
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 130, 136, 144, 160, 192, 260, 264, 272, 288, 320, 385, 513, 520, 528, 544, 576, 644, 770, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 3200, 3328, 3584, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 5248, 5376, 5632, 6144, 6272, 6400, 6656, 7168]
def colours : List (List Nat) := [[70, 98, 144, 1025, 6144, 6400, 6656], [25, 41, 49, 576, 1028, 2304, 4224], [14, 42, 44, 385, 1536, 2064, 4160], [11, 67, 73, 74, 160, 3072, 3328, 3584, 4100], [21, 69, 81, 84, 264, 1056, 2176, 4608], [136, 288, 528, 1088, 2052, 4098], [13, 28, 76, 130, 2080, 5120, 5376, 5632], [7, 35, 37, 38, 320, 1040, 2560, 4104], [22, 50, 52, 520, 1280, 2112, 4097], [56, 88, 104, 112, 644, 1026, 2049, 4352], [97, 100, 770, 1152, 2056, 4112], [192, 272, 513, 1032, 2050, 4128], [19, 26, 82, 260, 544, 3200, 5248, 6272, 7168]]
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
end EFL13M33Three.Outside.PlaneDom3
