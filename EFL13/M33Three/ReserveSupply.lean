module
public import EFL13.M33Three.ReserveOutside
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

variable {u v h : Fin 13}
theorem small_low (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (hard : Hard Q) (hx : x ∈ low Q 2) : degree S x ≤ 1 := by
  obtain ⟨B,hb,xb,y,hy,xy,yb⟩ := hard.2 _ hx
  exact (omitted lin b sub crit hb xb yb xy (mem_filter.mp hx).2 (mem_filter.mp hy).2).2.1

theorem absent_line (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (hard : Hard Q) (hx : x ∈ low Q 2) (dv : degree Q v = 3)
    (xl : x ∈ L) (vl : v ∈ L) : L ∉ S := by
  have sm := small_low lin b sub crit hard hx
  have dx := (mem_filter.mp hx).2
  have ne : x ≠ v := by grind
  intro hl
  have := score lin sub crit hl xl vl ne (fun p => (deg_mono sub p).trans (b.upper p))
  have := deg_mono sub v
  omega

theorem missing_count (sub : S ⊆ tri Q) (dv : degree Q v = 3) :
    (atPt (tri Q) v \ atPt S v).card + degree S v = 3 := by
  rw [card_sdiff_of_subset (show atPt S v ⊆ atPt (tri Q) v from filter_subset_filter _ sub),degree,tri_sub sub]
  have le := card_le_card (filter_subset_filter (fun U : Line => v ∈ U) sub)
  change (atPt (tri Q) v).card = 3 at dv
  change (atPt (tri Q) v).card - (atPt S v).card + (atPt S v).card = 3
  exact (Nat.sub_add_cancel le).trans dv

theorem supply (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (hard : Hard Q)
    (du : degree Q u = 3) (dv : degree Q v = 3)
    (su : degree S u = 3) (sv : 2 ≤ degree S v) :
    (∀ p ∈ low Q 2, u ∈ helpers Q p) ∧ ∃ y ∈ low Q 2, v ∈ helpers Q y := by
  have witness (p w) (hp : p ∈ low Q 2) (dw : degree Q w = 3) (bad : w ∉ helpers Q p) :
      ∃ U ∈ atPt (tri Q) w \ atPt S w, p ∈ U := by
    have ws : w ∈ support Q p := by
      by_contra no
      exact bad (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw⟩,no⟩)
    obtain ⟨U,hu,wu⟩ := mem_biUnion.mp ws
    obtain ⟨ut,pu⟩ := mem_filter.mp hu
    have notS := absent_line lin b sub crit hard hp dw pu (show w ∈ U from wu)
    exact ⟨U,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ut,wu⟩,fun m => notS (mem_filter.mp m).1⟩,pu⟩
  constructor
  · intro p hp
    by_contra no
    obtain ⟨U,hu,_⟩ := witness p u hp du no
    have := card_pos.mpr (show (atPt (tri Q) u \ atPt S u).Nonempty from ⟨U,hu⟩)
    have := missing_count sub du
    omega
  by_contra! no
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low Q 2).card by rw [b.twos]; decide)
  obtain ⟨B,hb,_⟩ := witness x v hx dv (no _ hx)
  obtain ⟨bt,vb⟩ := mem_filter.mp (mem_sdiff.mp hb).1
  have sm : (atPt (tri Q) v \ atPt S v).card ≤ 1 := by
    have := missing_count sub dv
    omega
  have inc : low Q 2 ⊆ B.erase v := by
    intro p hp
    obtain ⟨U,hu,pu⟩ := witness p v hp dv (no _ hp)
    have eq := card_le_one.mp sm _ hu _ hb
    have := (mem_filter.mp hp).2
    exact mem_erase.mpr ⟨by grind,eq ▸ pu⟩
  have le := card_le_card inc
  rw [b.twos,card_erase_of_mem vb,(mem_filter.mp bt).2] at le
  omega
end EFL13M33Three.Outside.Regular.Reserve
