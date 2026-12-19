module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.WideDomain
open EFLTree EFLMask EFL13Geometry EFLTwoFivesTwoQuads EFLFastCheck
open EFL13Completion EFL13RankSixCatalogue Finset
def active : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 385, 513, 514, 516, 520, 528, 544, 576, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1537, 1538, 1540, 1544, 1552, 1568, 1600, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2688, 2816, 3200, 3328, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4736, 4864, 5248, 5376, 6144]
def colours : List (List Nat) := [[25, 28, 56, 1026, 2688, 2816, 4160], [50, 98, 112, 132, 1025, 1537, 2056], [19, 67, 81, 82, 136, 288, 1028, 1540, 6144], [41, 73, 97, 104, 258, 528, 1552, 4100], [22, 70, 84, 385, 1032, 1544, 2080], [130, 264, 1088, 1600, 2064, 4128], [7, 11, 13, 320, 544, 1568, 4112], [192, 272, 513, 1056, 2052, 4098], [69, 76, 100, 1040, 2050, 4736, 4864], [14, 38, 42, 44, 144, 576, 2049, 5376], [35, 260, 520, 3200, 5248], [26, 74, 88, 160, 516, 3328, 4097], [21, 37, 49, 52, 514, 1538, 2112, 4104]]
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
end EFL13M33Three.Outside.WideDomain
