module
public import EFL13.M33Three.ReserveBlock
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {h u v : Fin 13}

theorem helpers_four (lin : Linear Q) (b : Balanced Q) (dx : degree Q x = 2)
    (dy : degree Q y = 2) (xy : x ≠ y) (m : L ∈ tri Q) (xl : x ∈ L) (yl : y ∈ L) :
    4 ≤ (helpers Q x).card := by
  have sub : ({x,y} : Line) ⊆ support Q x \ normal Q := by
    refine insert_subset (mem_sdiff.mpr ⟨in_support m xl xl,?_⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨in_support m xl yl,?_⟩))
    · simp [normal,dx]
    · simp [normal,dy]
  have ge := card_le_card sub
  rw [card_pair xy] at ge
  have a := card_sdiff_add_card_inter (support Q x) (normal Q)
  rw [inter_comm,support_size lin x (by omega),dx] at a
  have d := card_sdiff_add_card_inter (normal Q) (support Q x)
  rw [seven b] at d
  unfold helpers
  omega

theorem one_of_two (lin : Linear Q) (b : Balanced Q)
    (size : 4 ≤ (helpers Q x).card) (ht : T ∈ tri Q) (hl : L ∈ tri Q) (ne : T ≠ L)
    (th : h ∈ T) (lh : h ∈ L)
    (tn : T.erase h ⊆ normal Q) (ln : L.erase h ⊆ normal Q) :
    ∃ U ∈ ({T,L} : Family), ∃ p ∈ U, p ∈ helpers Q x := by
  have d : Disjoint (T.erase h) (L.erase h) :=
    punctured_disjoint lin h (mem_filter.mp ht).1 (mem_filter.mp hl).1 th lh ne
  have n : (T.erase h ∪ L.erase h).card = 4 := by
    rw [card_union_of_disjoint d,card_erase_of_mem th,card_erase_of_mem lh,
      (mem_filter.mp ht).2,(mem_filter.mp hl).2]
  have s : helpers Q x ⊆ normal Q := sdiff_subset
  have le := card_le_card (union_subset (union_subset tn ln) s)
  rw [seven b] at le
  have eq := card_union_add_card_inter (T.erase h ∪ L.erase h) (helpers Q x)
  obtain ⟨p,hp⟩ := card_pos.mp
    (show 0 < ((T.erase h ∪ L.erase h) ∩ helpers Q x).card by omega)
  obtain ⟨pm,ph⟩ := mem_inter.mp hp
  rcases mem_union.mp pm with m|m
  · exact ⟨T,by simp,p,(mem_erase.mp m).2,ph⟩
  · exact ⟨L,by simp,p,(mem_erase.mp m).2,ph⟩

theorem find (lin : Linear Q) (b : Balanced Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (same : high S = high Q)
    (dx : degree Q x = 2) (dy : degree Q y = 2) (dz : degree Q z = 2)
    (lows : low Q 2 = {x,y,z}) (xy : x ≠ y) (m : L ∈ tri Q) (xl : x ∈ L) (yl : y ∈ L) :
    ∃ T ∈ tri Q, ∃ h ∈ high Q, h ∈ T ∧ Alone Q T h ∧ Clean Q T ∧ ∃ u ∈ T, u ∈ helpers Q x := by
  obtain ⟨_,smallX,smallY⟩ := omitted lin b sub crit m xl yl xy dx dy
  obtain ⟨h,hh,avoidZ⟩ := avoid b dz
  obtain ⟨U,V,ne,a,c⟩ := two_only lin b hh
  have clean (W) (aw : Alone Q W h) : Clean Q W := by
    intro p pw
    have := b.lower p
    by_contra! no
    have lo : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [lows,mem_insert,mem_insert,mem_singleton] at lo
    rcases lo with rfl|rfl|rfl
    · exact excludes lin b sub crit same smallX hh aw pw
    · exact excludes lin b sub crit same smallY hh aw pw
    · exact avoidZ W aw pw
  have norm (W) (aw : Alone Q W h) : W.erase h ⊆ normal Q := by
    intro p hp
    obtain ⟨ph,pw⟩ := mem_erase.mp hp
    refine mem_filter.mpr ⟨mem_univ _,le_antisymm ?_ (clean W aw p pw)⟩
    by_contra! ge
    exact ph (aw.2.2 p pw (mem_filter.mpr ⟨mem_univ _,ge⟩))
  obtain ⟨T,ht,u,ut,hu⟩ := one_of_two lin b (helpers_four lin b dx dy xy m xl yl)
    a.1 c.1 ne a.2.1 c.2.1 (norm _ a) (norm _ c)
  have at' : Alone Q T h := by rw [mem_insert,mem_singleton] at ht; grind
  exact ⟨T,at'.1,h,hh,at'.2.1,at',clean _ at',u,ut,hu⟩
end EFL13M33Three.Outside.Regular.Reserve
