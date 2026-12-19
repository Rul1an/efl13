module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.Cost129Tab0
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [19, 28, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 257, 258, 260, 261, 262, 264, 265, 266, 272, 288, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1184, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2304, 2320, 2336, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4352, 4368, 4384, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[132, 264, 266, 1104, 2049, 4608], [19, 520, 1184, 2052, 4160, 4416], [72, 74, 513, 2304, 2320, 2336, 2432, 4100], [36, 37, 38, 768, 1032, 2176, 2192], [34, 42, 68, 69, 144, 1280, 6144], [65, 73, 1028, 2050, 4352, 4368, 4384, 4480], [129, 133, 137, 320, 560, 2368, 4098], [40, 41, 258, 262, 704, 3072, 4112], [257, 265, 516, 1026, 2080, 2144, 4224, 4240], [28, 33, 384, 514, 2112, 5120], [96, 130, 134, 272, 1025, 2560, 4104], [136, 138, 260, 261, 1536, 2064, 4128, 4192], [66, 70, 288, 2056, 4097]]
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
end EFL13M33Three.Outside.Cost129Tab0
namespace EFL13M33Three.Outside.Cost129Tab1
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 35, 44, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 257, 258, 260, 261, 262, 264, 265, 266, 272, 288, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1184, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2304, 2320, 2336, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4352, 4368, 4384, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[132, 134, 513, 1104, 2056, 4128, 4384], [18, 22, 257, 265, 3072, 4160, 4192], [65, 73, 768, 1028, 2176, 2192, 4098], [20, 514, 1032, 2304, 2336, 2368, 2432, 4097], [44, 1025, 2050, 4352, 4368, 4416, 4480], [35, 264, 704, 2052, 4112], [24, 25, 26, 320, 516, 1184, 6144], [72, 144, 260, 261, 262, 2560, 4240], [17, 21, 288, 520, 1026, 2112, 4224], [68, 69, 130, 272, 1536, 2320, 4104], [66, 70, 74, 384, 560, 2049, 5120], [96, 129, 133, 258, 266, 2064, 4608], [136, 137, 138, 1280, 2080, 2144, 4100]]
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
end EFL13M33Three.Outside.Cost129Tab1
namespace EFL13M33Three.Outside.Cost129Tab2
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 67, 76, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 257, 258, 260, 261, 262, 264, 265, 266, 272, 288, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1184, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2304, 2320, 2336, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4352, 4368, 4384, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[33, 37, 41, 384, 514, 1104, 2432, 4480], [96, 144, 264, 266, 516, 3072, 4097], [76, 513, 1026, 2064, 2192, 2320, 4128], [257, 265, 560, 2050, 4100], [132, 258, 1032, 2049, 4160, 4192], [18, 26, 129, 133, 288, 2112, 5120], [20, 21, 22, 40, 320, 2176, 4608], [260, 261, 262, 520, 2080, 2144, 4224, 4240], [17, 130, 134, 1536, 2304, 2336, 2368, 4104], [36, 67, 1280, 2056, 4112], [136, 137, 138, 1028, 2560, 4352, 4368, 4384, 4416], [24, 25, 768, 1184, 2052, 4098], [34, 38, 42, 272, 704, 1025, 6144]]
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
end EFL13M33Three.Outside.Cost129Tab2
namespace EFL13M33Three.Outside.Cost129Tab3
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 131, 140, 144, 257, 258, 260, 261, 262, 264, 265, 266, 272, 288, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1184, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2304, 2320, 2336, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4352, 4368, 4384, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[17, 21, 25, 514, 3072, 4352, 4384, 4416, 4480], [68, 69, 768, 1184, 2056, 4098], [33, 37, 41, 1026, 2304, 2320, 2368, 4224], [20, 40, 704, 1280, 2050, 4097], [34, 42, 257, 1028, 2560, 4112, 4240], [24, 26, 65, 288, 2336, 4100], [264, 265, 266, 516, 2064, 2192, 4160, 4192], [36, 38, 144, 320, 513, 1032, 6144], [66, 70, 74, 384, 560, 2049, 5120], [140, 258, 1025, 2112, 2144, 4608], [260, 261, 262, 1104, 2080, 4104], [96, 131, 272, 520, 2052, 4368], [18, 22, 72, 73, 1536, 2176, 2432, 4128]]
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
end EFL13M33Three.Outside.Cost129Tab3
namespace EFL13M33Three.Outside.Cost129Tab4
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 259, 268, 272, 288, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1184, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2304, 2320, 2336, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4352, 4368, 4384, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[34, 42, 704, 1280, 2052, 4097], [24, 68, 513, 2050, 4352, 4384, 4480], [65, 69, 560, 1026, 2176, 2432, 4104], [36, 37, 38, 520, 2064, 2192, 4160, 4416], [72, 73, 74, 288, 516, 3072, 4224, 4240], [66, 70, 129, 137, 272, 2080, 4368], [18, 22, 26, 384, 1536, 2049, 4128, 4192], [20, 259, 1184, 2056, 4608], [33, 268, 514, 1104, 6144], [40, 41, 144, 320, 1028, 2560, 4098], [96, 132, 133, 134, 768, 1032, 4112], [136, 138, 1025, 2304, 2320, 2336, 4100], [17, 21, 25, 130, 2112, 2144, 2368, 5120]]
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
end EFL13M33Three.Outside.Cost129Tab4
namespace EFL13M33Three.Outside.Cost129Tab5
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [19, 28, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 160, 257, 258, 260, 261, 262, 264, 265, 266, 272, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1152, 1312, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2208, 2304, 2320, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4256, 4352, 4368, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[68, 69, 70, 768, 2056, 4224, 4240, 4256], [72, 73, 384, 560, 1028, 2050, 4480], [19, 260, 1536, 2080, 2144, 2208, 4104], [66, 74, 272, 513, 1152, 2052, 4128], [40, 42, 129, 133, 2560, 4352, 4368, 4416], [132, 134, 520, 1025, 2304, 2320, 4160, 4192], [33, 37, 41, 144, 320, 2368, 4098], [160, 264, 265, 516, 1026, 2112, 4112], [36, 38, 65, 1032, 2176, 2192, 2432, 4608], [96, 258, 262, 266, 2049, 5120], [130, 138, 257, 261, 1104, 6144], [136, 137, 514, 1312, 2064, 4100], [28, 34, 704, 3072, 4097]]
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
end EFL13M33Three.Outside.Cost129Tab5
namespace EFL13M33Three.Outside.Cost129Tab6
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 35, 44, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 160, 257, 258, 260, 261, 262, 264, 265, 266, 272, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1152, 1312, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2208, 2304, 2320, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4256, 4352, 4368, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[132, 133, 134, 768, 1104, 2080, 4104], [20, 35, 1152, 2056, 4608], [65, 69, 560, 1032, 2176, 2432, 4098], [66, 260, 261, 520, 3072, 4224, 4240, 4256], [44, 513, 2050, 4352, 4368, 4416, 4480], [17, 21, 25, 384, 514, 2112, 2144, 5120], [18, 22, 26, 160, 320, 1536, 2208, 4097], [258, 262, 266, 704, 2049, 4112], [68, 70, 129, 137, 272, 2560, 4128], [24, 96, 130, 257, 1028, 6144], [144, 264, 265, 1026, 2052, 4160, 4192], [72, 73, 74, 516, 1312, 2064, 2192], [136, 138, 1025, 2304, 2320, 2368, 4100]]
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
end EFL13M33Three.Outside.Cost129Tab6
namespace EFL13M33Three.Outside.Cost129Tab7
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 67, 76, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 160, 257, 258, 260, 261, 262, 264, 265, 266, 272, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1152, 1312, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2208, 2304, 2320, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4256, 4352, 4368, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[34, 38, 513, 1152, 2056, 4352, 4368, 4416], [96, 129, 133, 137, 272, 1536, 2320, 4098], [76, 1026, 2176, 2192, 2208, 2432, 4608], [40, 67, 384, 516, 2064, 4480], [17, 21, 704, 1312, 2050, 4104], [260, 262, 520, 1025, 2080, 2144, 4112, 4240], [24, 25, 514, 1028, 2304, 2368, 4224, 4256], [36, 37, 144, 258, 1032, 2560, 4160], [33, 41, 132, 134, 768, 1104, 6144], [130, 320, 560, 2052, 4097], [20, 22, 160, 264, 265, 2112, 5120], [26, 42, 138, 266, 2049, 4100], [18, 136, 257, 261, 3072, 4128, 4192]]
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
end EFL13M33Three.Outside.Cost129Tab7
namespace EFL13M33Three.Outside.Cost129Tab8
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 131, 140, 144, 160, 257, 258, 260, 261, 262, 264, 265, 266, 272, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1152, 1312, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2208, 2304, 2320, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4256, 4352, 4368, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[144, 260, 261, 520, 1026, 2112, 2144], [68, 70, 257, 265, 1536, 2064, 4224, 4256], [96, 140, 272, 513, 2320, 4098], [40, 42, 65, 69, 768, 1152, 6144], [24, 25, 258, 262, 704, 3072, 4128], [20, 21, 22, 160, 1032, 2304, 2368, 4608], [264, 266, 516, 1104, 2080, 2208, 4097], [36, 72, 73, 2050, 4112, 4240, 4368], [33, 37, 41, 514, 2176, 2192, 2432, 5120], [34, 38, 1025, 2056, 4352, 4416, 4480], [18, 26, 384, 1028, 2049, 4160, 4192], [17, 66, 74, 1312, 2560, 4100], [131, 320, 560, 2052, 4104]]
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
end EFL13M33Three.Outside.Cost129Tab8
namespace EFL13M33Three.Outside.Cost129Tab9
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [17, 18, 20, 21, 22, 24, 25, 26, 33, 34, 36, 37, 38, 40, 41, 42, 65, 66, 68, 69, 70, 72, 73, 74, 96, 129, 130, 132, 133, 134, 136, 137, 138, 144, 160, 259, 268, 272, 320, 384, 513, 514, 516, 520, 560, 704, 768, 1025, 1026, 1028, 1032, 1104, 1152, 1312, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2144, 2176, 2192, 2208, 2304, 2320, 2368, 2432, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4192, 4224, 4240, 4256, 4352, 4368, 4416, 4480, 4608, 5120, 6144]
def colours : List (List Nat) := [[40, 42, 65, 69, 2176, 2192, 2432, 5120], [17, 268, 704, 1026, 6144], [96, 132, 134, 272, 513, 1032, 2320, 4192], [136, 138, 560, 2049, 4100], [33, 41, 68, 130, 3072, 4112, 4368], [18, 26, 384, 516, 2112, 2144, 4097], [20, 21, 22, 520, 2080, 2208, 4352, 4416], [66, 70, 74, 1025, 2560, 4224, 4240, 4480], [160, 259, 1104, 2052, 4104], [36, 37, 144, 320, 1536, 2056, 4098], [129, 133, 137, 514, 1312, 2064, 4160], [24, 25, 34, 38, 1152, 2304, 2368, 4608], [72, 73, 768, 1028, 2050, 4128, 4256]]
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
end EFL13M33Three.Outside.Cost129Tab9
