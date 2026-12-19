module
public import EFL13.M20.Telling
public import EFL13.Geometry
public import EFL13.Critical
@[expose] public section

namespace EFLReserveRows
open Finset EFL13Geometry
abbrev row (A : Family) (x : Fin 13) := A.filter (x ∈ ·)

theorem row_outside {Q A : Family} {F : Line} (g : EFLLeeg15.Lineair Q)
    (sub : A ⊆ Q) (hit : ∀ L ∈ A, ¬ Disjoint L F)
    {z : Fin 13} (outside : z ∉ F) : (row A z).card ≤ F.card := by
  have pick : ∀ L ∈ row A z, ∃ x ∈ F, x ∈ L := by
    intro L h
    obtain ⟨x,xl,xf⟩ := not_disjoint_iff.mp (hit L (mem_filter.mp h).1)
    exact ⟨x,xf,xl⟩
  choose! w hw using pick
  apply card_le_card_of_injOn w
  · exact fun L h => (hw L h).1
  · intro L hl M hm eq
    obtain ⟨l,zl⟩ := mem_filter.mp hl
    obtain ⟨m,zm⟩ := mem_filter.mp hm
    have ne : w L ≠ z := fun e => outside (e ▸ (hw L hl).1)
    exact EFLLeeg15.uniekL g (sub l) (sub m) ne (hw L hl).2 zl (eq ▸ (hw M hm).2) zm

/-- Count neighbours in the anchored part by the unique anchor, the
remaining points, and the optional exterior neighbours of the line. -/
theorem anchored_neighbors {Q A H : Family} {F L : Line} {x : Fin 13}
    (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (sizeF : F.card = 5)
    (sub : A ⊆ Q.erase F) (hit : ∀ N ∈ A, ¬ Disjoint N F) (inside : L ∈ A)
    (onF : x ∈ F) (onL : x ∈ L) :
    (EFLCritical.neighbors H L).card ≤ (row A x).card - 1 + 4*(L.card-1) +
      ((EFLCritical.neighbors H L) \ A).card := by
  let V := EFLCritical.neighbors H L
  let pencil := (row A x).erase L
  let off := (L.erase x).biUnion (fun z => (row A z).erase L)
  have incl : V ∩ A ⊆ pencil ∪ off := by
    intro M h
    obtain ⟨v,a⟩ := mem_inter.mp h
    obtain ⟨removed,z,hz⟩ := mem_filter.mp v
    obtain ⟨zl,zm⟩ := mem_inter.mp hz
    have ne := (mem_erase.mp removed).1
    by_cases e : z=x
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨a,e ▸ zm⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨e,zl⟩,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨a,zm⟩⟩⟩)
  have pencilSize : pencil.card = (row A x).card - 1 := card_erase_of_mem (mem_filter.mpr ⟨inside,onL⟩)
  have bound (z) (hz : z ∈ L.erase x) : ((row A z).erase L).card ≤ 4 := by
    obtain ⟨ne,zl⟩ := mem_erase.mp hz
    obtain ⟨lf,lq⟩ := mem_erase.mp (sub inside)
    have exterior : z ∉ F := fun zf => lf (EFLLeeg15.uniekL g lq hF ne zl onL zf onF)
    have le := row_outside g (fun N hN => (mem_erase.mp (sub hN)).2) hit exterior
    rw [sizeF] at le
    rw [card_erase_of_mem (mem_filter.mpr ⟨inside,zl⟩)]
    change (row A z).card - 1 ≤ 4
    omega
  have offBound := card_biUnion_le.trans (sum_le_sum bound)
  change off.card ≤ ∑ _ ∈ L.erase x, 4 at offBound
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem onL,Nat.mul_comm] at offBound
  have small := (card_le_card incl).trans (card_union_le pencil off)
  have eq := card_sdiff_add_card_inter V A
  change V.card ≤ _ + (V \ A).card
  omega

end EFLReserveRows
