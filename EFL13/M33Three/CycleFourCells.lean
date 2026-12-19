module
public import EFL13.M33Three.CycleIsolatedCell
public import EFL13.M33Three.CyclePointFrame
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13RankSixCatalogue Outside Finset

private theorem misses : ∀ i : Fin 2, ∀ e ∈ GraphBook.graph 23040, i.castLE (by decide) ∉ e := by decide +kernel

/-- Each of the two isolated vertices of the numbered four-cycle has a
physical triple occupying a cell of the two anchor sides. -/
theorem four_cells {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 6 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2)
    (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ)
    (edges : (GraphBook.graph 23040).image (fun E => E.map f) = outsideEdges Q (A ∪ B)ᶜ)
    (i : Fin 2) :
    ∃ (x : ↥(A \ B)) (y : ↥(B \ A)), {x.val,y.val,f (i.castLE (by decide))} ∈ tri Q := by
  let j : Fin 6 := i.castLE (by decide)
  have ho : f j ∈ (A ∪ B)ᶜ := by rw [← out]; exact mem_map_of_mem f (mem_univ j)
  obtain ⟨_,_,_,point⟩ := six_cycle_geometry lin ha hb a b meet many low
  apply isolated_cell lin ha hb a b ho
  obtain left | right := point (f j) ho
  · exact left.1
  · have no : ((outsideEdges Q (A ∪ B)ᶜ).filter (f j ∈ ·)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E h
      obtain ⟨hE,hp⟩ := mem_filter.mp h
      rw [← edges] at hE
      obtain ⟨e,he,rfl⟩ := mem_image.mp hE
      exact misses i e he ((mem_map' f).mp hp)
    have two := right.2
    unfold hits at two
    rw [no,card_empty] at two
    contradiction

end EFL13M33Three.SixCycles
