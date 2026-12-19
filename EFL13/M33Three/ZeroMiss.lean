module
public import EFL13.M33Three.ZeroFrame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

theorem unique_other (g : Frame Q F) (hh : h ∈ low Q 4) (ht : T ∈ tri Q)
    (th : h ∈ T) (xt : x ∈ T) (ne : x ≠ h) : x ∈ normal Q := by
  refine mem_filter.mpr ⟨mem_univ _,(g.toData.member ht xt).resolve_right ?_⟩
  intro hi
  exact ne (card_le_one.mp (g.toData.sparse ht) _ (mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,xt⟩) _ (mem_inter.mpr ⟨hh,th⟩))

theorem omitted_point (g : Frame Q F) (hh : h ∈ low Q 4) :
    ∃ x ∈ normal Q, ∀ p ∈ normal Q, p ∉ support Q h ↔ p = x := by
  have dh := (mem_filter.mp hh).2
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < degree Q h by omega)
  have pin : h ∈ support Q h := mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩
  have sub : (support Q h).erase h ⊆ normal Q := by
    intro p hp
    obtain ⟨ne,ps⟩ := mem_erase.mp hp
    obtain ⟨B,hb,pb⟩ := mem_biUnion.mp ps
    exact unique_other g hh (mem_filter.mp hb).1 (mem_filter.mp hb).2 pb ne
  have cnt : (normal Q \ (support Q h).erase h).card = 1 := by
    rw [card_sdiff_of_subset sub,g.toData.sizes.2.2.2.1,card_erase_of_mem pin,
      support_size g.lin h (by omega),dh]
  obtain ⟨x,eq⟩ := card_eq_one.mp cnt
  have nx := (mem_sdiff.mp (show x ∈ normal Q \ (support Q h).erase h by simp [eq])).1
  refine ⟨x,nx,?_⟩
  intro p np
  have := (mem_filter.mp np).2
  have ne : p ≠ h := by grind
  have e : p ∈ normal Q \ (support Q h).erase h ↔ p = x := by rw [eq,mem_singleton]
  simpa [np,ne] using e

def hits (Q : Family) (x : Fin 13) := (low Q 4).filter (fun h => x ∈ support Q h)

theorem hit_count (g : Frame Q F) (nx : x ∈ normal Q) :
    (hits Q x).card = if x ∈ F then 2 else 3 := by
  let G := atPt (tri Q) x
  have size : G.card = 3 := (mem_filter.mp nx).2
  have eq : hits Q x = (G.erase F).biUnion (fun T => low Q 4 ∩ T) := by
    ext h
    constructor
    · intro m
      obtain ⟨hh,xh⟩ := mem_filter.mp m
      obtain ⟨B,hb,xb⟩ := mem_biUnion.mp xh
      obtain ⟨bt,bh⟩ := mem_filter.mp hb
      have ne : B ≠ F := by
        rintro rfl
        have := (mem_filter.mp (g.inside bh)).2
        have := (mem_filter.mp hh).2
        omega
      exact mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨bt,xb⟩⟩,mem_inter.mpr ⟨hh,bh⟩⟩
    intro m
    obtain ⟨B,hb,hh⟩ := mem_biUnion.mp m
    obtain ⟨bt,xb⟩ := mem_filter.mp (mem_erase.mp hb).2
    exact mem_filter.mpr ⟨(mem_inter.mp hh).1,in_support bt (mem_inter.mp hh).2 xb⟩
  have dis (B) (hb : B ∈ G.erase F) (C) (hc : C ∈ G.erase F) (ne : B ≠ C) :
      Disjoint (low Q 4 ∩ B) (low Q 4 ∩ C) := by
    apply disjoint_left.mpr
    intro h hB hC
    obtain ⟨bt,xb⟩ := mem_filter.mp (mem_erase.mp hb).2
    obtain ⟨ct,xc⟩ := mem_filter.mp (mem_erase.mp hc).2
    have same := card_le_one.mp (g.lin B (mem_filter.mp bt).1 C (mem_filter.mp ct).1 ne) x
      (mem_inter.mpr ⟨xb,xc⟩) h (mem_inter.mpr ⟨(mem_inter.mp hB).2,(mem_inter.mp hC).2⟩)
    have := (mem_filter.mp nx).2
    have := (mem_filter.mp (mem_inter.mp hB).1).2
    grind
  have one (B) (hb : B ∈ G.erase F) :=
    g.other B (mem_filter.mp (mem_erase.mp hb).2).1 (mem_erase.mp hb).1
  rw [eq,card_biUnion dis,sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  split
  next hx => rw [card_erase_of_mem (show F ∈ G from mem_filter.mpr ⟨g.ft,hx⟩),size]
  next hx => rw [erase_eq_of_notMem (show F ∉ G from fun m => hx (mem_filter.mp m).2),size]
end EFL13M33Three.Outside.Regular.Zero
