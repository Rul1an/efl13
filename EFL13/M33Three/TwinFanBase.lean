module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.FanoLabel
public import EFL13.M33Three.FanoDomain
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TwinFan
open EFL13Geometry EFL13Completion Finset EFLMask
variable {F L M A B G T : Line} {Q : Family}

open EFLTree EFLTwoFivesTwoQuads EFLFastCheck EFL13RankSixCatalogue

def allow (n f l m : Nat) : Bool :=
  (n == 3 && (l == 3 || m == 3)) ||
  (((n == 3 && (f == 0 || f == 3)) || (n == 2 && decide (f ≤ 1))) &&
    decide (l ≤ 1) && decide (m ≤ 1))

def test (f l m a : Nat) := allow (overlap 13 a a)
  (overlap 13 f a) (overlap 13 l a) (overlap 13 m a)

def Root (F L M : Line) :=
  ∃ (domain : List Nat) (tree : Tree),
    (shortMasks 13).all (fun a =>
      !(test (mask F) (mask L) (mask M) a) || domain.contains a) = true ∧
    EFLFastCheck.accepted domain tree = true

def Shape (Q : Family) (F L M : Line) : Prop :=
  ∀ T ∈ Q, allow T.card (F ∩ T).card (L ∩ T).card (M ∩ T).card = true

theorem Root.colour (r : Root G A B) (lin : EFL13Geometry.Linear Q)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3) (all : Shape Q F L M)
    (σ : Equiv.Perm (Fin 13)) (hf : F.map σ.toEmbedding = G)
    (hl : L.map σ.toEmbedding = A) (hm : M.map σ.toEmbedding = B) : Colorable Q := by
  obtain ⟨domain,tree,lookup,ok⟩ := r
  apply colorable_of_permFamily σ
  have linear : EFL13Geometry.Linear (permFamily σ Q) := by
    intro X hx Y hy ne
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
    rw [← map_inter,card_map]
    exact lin _ hu _ hv (fun eq => ne (eq ▸ rfl))
  have sub : ∀ a, encoded (permFamily σ Q) a → a ∈ domain := by
    rintro a ⟨T,ht,rfl⟩
    obtain ⟨U,u,rfl⟩ := mem_image.mp ht
    let V := U.map σ.toEmbedding
    have sm := short_of_card V (by simpa [V] using sizes U u)
    have yes := List.all_eq_true.mp lookup (mask V) (mem_shortMasks sm)
    have hit : test (mask G) (mask A) (mask B) (mask V) = true := by
      rw [test,← hf,← hl,← hm,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
      simp only [V,← map_inter,card_map]
      exact all U u
    rw [hit] at yes
    exact List.contains_iff_mem.mp yes
  obtain ⟨c,hc⟩ := subtype_pullback (EFLFastCheck.accepted_sound (encoded_linear linear) tree domain sub ok)
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,Finset.mem_inter.mpr ⟨xa,xb⟩⟩⟩

end EFL13M33Three.Outside.Regular.TwinFan
