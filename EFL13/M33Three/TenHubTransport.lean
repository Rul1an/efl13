module
public import EFL13.M33Three.TenHubBook.Conclusion
public import EFL13.M33Three.TenUnlinked

@[expose] public section
namespace EFL13M33Three.TenHubBook
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

def Represented (Q : Family) : Prop :=
  ∃ t ∈ keys, ∃ σ : Equiv.Perm (Fin 13), permFamily σ (tri Q) = decoded t

theorem physical {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (member : Represented Q) : Colorable Q := by
  obtain ⟨t,ht,σ,eq⟩ := member
  obtain ⟨c,bound,proper⟩ := MaskCompletion.transfer σ t lin sz
    (show tri Q ⊆ Q from filter_subset _ _)
    (fun L hL big => mem_filter.mpr ⟨hL,Nat.le_antisymm (cap L hL) big⟩) eq (palette ht)
  exact ⟨fun L => ⟨c L.val,bound _ L.property⟩,
    fun L M diff ⟨x,xl,xm⟩ he => proper _ L.property _ M.property
      (fun e => diff (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (congrArg Fin.val he)⟩

/-- All colour witnesses for the unlinked small-degree branch are discharged.
The remaining input is coverage of that branch by the 165 physical keys. -/
theorem ten_from_coverage {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 10) (apart : ¬ Linked Q 2)
    (cover : (∀ p, degree Q p ≤ 5) →
      ((highPoints Q 2).card=2 ∨ (highPoints Q 2).card=3) → Represented Q) : Colorable Q :=
  SixTripleStar.ten_from_at_most_five lin sz cap t
    (fun low => physical lin sz cap (cover low (ten_hub_count lin t apart low)))
end EFL13M33Three.TenHubBook
