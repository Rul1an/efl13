module
public import EFL13.M33Three.QuadNineQuota
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {p : Lab} {u : Shade}
theorem Quad.spareCell (S : Quad F L) (H : Line → Fin 4)
    (lab : Set.InjOn p (↑(outside L) : Set Point)) {a : Point} (ha : a ∈ L)
    {z : Cell} (mem : z ∈ cells p (free (outside L) p u (pairsAt F L a))) :
    (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L (combined F L p u H) a ∪ cols F L (combined F L p u H) z.1 := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp mem
  obtain ⟨k,off⟩ := mem_filter.mp m
  obtain ⟨hx,sp⟩ := mem_sdiff.mp k
  have xl := (mem_sdiff.mp hx).2
  refine ⟨S.spoke ha hx sp,?_⟩
  intro conflict
  rcases mem_union.mp conflict with left|right
  · obtain ⟨M,h,eq⟩ := mem_image.mp left
    obtain ⟨hm,am⟩ := mem_thru.mp h
    have skip : M ∉ outer F L := by
      intro q
      rw [combined,ite_eq_left q] at eq
      exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    rw [combined,ite_eq_right skip] at eq
    have e := low_inj eq
    change _ = p x at e
    apply off
    rw [← e]
    by_cases ml : M = L
    · simp [ml,taken]
    · simp only [ml,↓reduceIte]
      exact mem_insert_of_mem (mem_image_of_mem _ (hitAnchor hm ml ha am))
  · obtain ⟨M,h,eq⟩ := mem_image.mp right
    obtain ⟨hm,xm⟩ := mem_thru.mp h
    have ne : M ≠ L := fun e => xl (e ▸ xm)
    have skip : M ∉ outer F L := by
      intro q
      rw [combined,ite_eq_left q] at eq
      exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    rw [combined,ite_eq_right skip] at eq
    have e := low_inj eq
    simp only [ne,↓reduceIte] at e
    exact mid_off lab (off_sub M L) (S.flat skip hm ne) (mem_sdiff.mpr ⟨xm,xl⟩) e
theorem Order4.spare (T : Order4 F L) (S : Quad F L) (H : Line → Fin 4)
    (h : Good (outside L) p u T.R) :
    Nonempty (Supply F L (combined F L p u H)) := by
  let size (i : Fin 4) : Fin 5 := ⟨(T.R i).card, by
    rw [T.size S]
    exact Nat.lt_succ_of_le (S.row _ (T.anchor i).property).1⟩
  have ord : Antitone size := by
    intro i j ij
    change (T.R j).card ≤ (T.R i).card
    rw [T.size S,T.size S]
    exact T.sorted ij
  let pts (i : Fin 4) := free (outside L) p u (T.R i)
  have cap (i : Fin 4) : lo (T.R i).card ≤ (pts i).card :=
    (T.edge S i).capacity S.nine h.lab u
  obtain ⟨c,d,t⟩ := h.extra.bounds (cap 2) (cap 3)
  refine ⟨⟨T.index,T.unique,size,?_,ord (by decide),ord (by decide),ord (by decide),
    fun i => cells p (pts i),?_,fun i => cells_points p (pts i),?_,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    change (T.R (T.index a)).card = _
    rw [T.size S,T.back a ha]
  · intro a ha z m
    unfold pts Order4.R at m
    rw [T.back a ha] at m
    exact S.spareCell H h.lab ha m
  · intro i
    apply cells_shades h.lab
    exact fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  · rw [cells_card];exact cap 0
  · rw [cells_card];exact cap 1
  · rw [cells_card];exact c
  · rw [cells_card];exact d
  · rw [cells_both];exact t


end EFL13M33Three.QuadNine
