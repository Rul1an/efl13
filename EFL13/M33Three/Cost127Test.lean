module
public import EFL13.M33Three.ColourFamily
public import EFL13.M22.Kernel
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFLTree EFLMask EFL13Geometry EFL13Completion EFLFastCheck EFLTwoFivesTwoQuads EFL13RankSixCatalogue Finset

def fits (base : List Nat) (a : Nat) : Bool :=
  base.contains a || ((base.all fun t => decide (overlap 13 a t ≤ 1)) &&
    (overlap 13 a a == 2 ||
      (overlap 13 a 768 == 0 &&
       ((overlap 13 a 7 == 0 && overlap 13 a 248 == 2) ||
        (base.length == 9 && overlap 13 a 7 == 1 && overlap 13 a 4 == 1 && overlap 13 a 248 == 1)))))

def Solves (base : List Nat) : Prop :=
  ∀ (Q : Family), Linear Q → (∀ L ∈ Q, L.card = 2 ∨ L.card = 3) →
    (∀ L ∈ Q, fits base (mask L) = true) → Colorable Q

theorem sound {active base : List Nat} {colours : List (List Nat)}
    (checked : leafOK active colours = true)
    (hit : (shortMasks 13).all (fun a => !(fits base a) || active.contains a) = true) :
    Solves base := by
  intro Q lin sizes covers
  have inc : ∀ a, encoded Q a → a ∈ active := by
    rintro a ⟨L,hL,rfl⟩
    have sm := short_of_card L (sizes L hL)
    have ok := List.all_eq_true.mp hit (mask L) (mem_shortMasks sm)
    rw [covers L hL] at ok
    exact List.contains_iff_mem.mp ok
  obtain ⟨c,hc⟩ := subtype_pullback (leaf_sound (encoded_linear lin) inc checked)
  exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,Finset.mem_inter.mpr ⟨xa,xb⟩⟩⟩
end EFL13M33Three.Outside.Regular.Cost127
