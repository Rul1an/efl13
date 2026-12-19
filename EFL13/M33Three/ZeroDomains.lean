module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.ZeroDom3
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 12, 17, 18, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 513, 522, 532, 608, 896, 1026, 1033, 1060, 1072, 1092, 1104, 1156, 1168, 1184, 1216, 1284, 1296, 1312, 1344, 1536, 2052, 2065, 2066, 2072, 2081, 2082, 2088, 2096, 2113, 2114, 2120, 2128, 2177, 2178, 2184, 2192, 2208, 2240, 2305, 2306, 2312, 2320, 2336, 2368, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]
def colours : List (List Nat) := [[17, 160, 320, 522, 3072], [36, 136, 1026, 2113, 2305, 2368, 4112], [288, 513, 1312, 2072, 2120, 2128, 4098], [65, 1060, 1156, 1184, 2066, 2306, 2320, 4104], [33, 264, 532, 2114, 2240, 5120], [12, 48, 66, 896, 1072, 6144], [1104, 1296, 1344, 2177, 2178, 2184, 2208, 4100], [24, 34, 68, 257, 1092, 2082, 4224], [80, 132, 258, 1033, 2560, 4128], [18, 129, 1536, 2088, 2312, 2336, 4160], [7, 144, 608, 1168, 2192, 4352], [72, 130, 260, 1284, 2065, 2081, 2096, 4608], [40, 192, 272, 1216, 2052, 4097]]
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
end EFL13M33Three.Outside.ZeroDom3
namespace EFL13M33Three.Outside.ZeroDom4
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 9, 12, 18, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 513, 522, 532, 608, 896, 1026, 1036, 1041, 1060, 1064, 1092, 1096, 1156, 1160, 1184, 1216, 1284, 1288, 1312, 1344, 1536, 2052, 2057, 2066, 2072, 2081, 2082, 2088, 2096, 2113, 2114, 2120, 2128, 2177, 2178, 2184, 2192, 2208, 2240, 2305, 2306, 2312, 2320, 2336, 2368, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]
def colours : List (List Nat) := [[9, 258, 1156, 1184, 1216, 2057, 4112], [18, 33, 1160, 1288, 2052, 4160], [130, 288, 513, 1312, 2072, 2120, 2128, 4100], [72, 160, 257, 532, 1096, 2305, 4098], [12, 66, 129, 272, 1036, 2560, 4128], [24, 36, 1060, 2113, 2114, 2240, 4352], [192, 2081, 2082, 2088, 2096, 2336, 5120], [34, 132, 320, 1041, 2368, 4104], [48, 65, 260, 522, 3072, 4224], [144, 264, 608, 1026, 2312], [68, 136, 1536, 2066, 2306, 2320, 4097], [1092, 1284, 1344, 2177, 2178, 2184, 2192, 2208, 4608], [7, 40, 80, 896, 1064, 6144]]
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
end EFL13M33Three.Outside.ZeroDom4
namespace EFL13M33Three.Outside.ZeroDom5
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 9, 12, 17, 18, 24, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 513, 522, 532, 608, 896, 1026, 1036, 1048, 1057, 1092, 1096, 1104, 1156, 1160, 1168, 1216, 1284, 1288, 1296, 1344, 1536, 2052, 2057, 2065, 2066, 2072, 2082, 2088, 2096, 2113, 2114, 2120, 2128, 2177, 2178, 2184, 2192, 2208, 2240, 2305, 2306, 2312, 2320, 2336, 2368, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]
def colours : List (List Nat) := [[7, 40, 144, 320, 1168, 2192, 4608], [48, 136, 260, 1026, 2560, 4160], [72, 130, 272, 513, 1096, 2052, 4128], [192, 1216, 2065, 2066, 2096, 2320, 4104], [258, 2057, 2072, 2088, 2120, 2184, 5120], [9, 66, 288, 532, 3072, 4224], [68, 160, 522, 1092, 2305, 4112], [1284, 1288, 1296, 1344, 2082, 2178, 2208, 4097], [17, 132, 1536, 2306, 2312, 2336, 2368], [18, 257, 608, 1036, 1156, 1160, 6144], [12, 34, 80, 129, 1104, 2177, 4352], [24, 36, 65, 896, 1048, 2113, 4098], [264, 1057, 2114, 2128, 2240, 4100]]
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
end EFL13M33Three.Outside.ZeroDom5
