module
public import EFL13.M33Three.QuadNineVolumeExtend
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
set_option maxHeartbeats 4800000
variable {Q S : Family}

theorem enough {k : ℕ} (limit : k < 13) (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, k ≤ 2 * degree Q p + 1)
    (paint : ∃ c : Line → Fin k, Valid (tri Q) c) : Colorable Q := by
  have eq : tri Q ∪ pairs Q = Q := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro L h
    have := sz L h
    have := cap L h
    rcases (show L.card=2 ∨ L.card=3 by omega) with e|e
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
  have big : ∀ M ∈ tri Q, 3 ≤ M.card := fun _ h => (mem_filter.mp h).2.ge
  obtain ⟨c,hc⟩ := paint
  have lt : k < Fintype.card (Fin 13) := by simpa
  obtain ⟨f,hf,_⟩ := Volume.of_load (H := tri Q) (F := pairs Q) (by rw [eq]; exact lin)
    big (fun _ h => (mem_filter.mp h).2) lt
    (fun p => (low p).trans (Nat.add_le_add_right (Volume.twice big p) _)) c hc
  rw [eq] at hf
  let g : Line → Fin 13 := fun M => ⟨(f M).val,by simpa using (f M).isLt⟩
  refine ⟨fun T => g T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hf p (mem_filter.mpr ⟨A.property,hp⟩) (mem_filter.mpr ⟨B.property,hq⟩)
    (Fin.ext (congrArg Fin.val e))))

theorem seven (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (low : ∀ p, 3 ≤ degree Q p)
    (peel : Degenerate 6 (tri Q)) : Colorable Q := by
  apply enough (k:=7) (by decide) lin sz cap (fun p => by have := low p; omega)
  obtain ⟨c,h⟩ := colour_of_degenerate peel
  refine ⟨c,?_⟩
  intro p A ha B hb eq
  obtain ⟨a,pa⟩ := mem_filter.mp ha
  obtain ⟨b,pb⟩ := mem_filter.mp hb
  by_contra ne
  exact h A a B b ne ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩ eq

end EFL13M33Three.Outside.Regular.Core14
