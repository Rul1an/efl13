module
public import EFL13.M33Three.ReciprocalTwoBatchLow332
public import EFL13.M33Three.AlmostColour
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 3600000
variable {Q G : Family} {Y : Line} {c w : Fin 13} {f : Line → Fin 13}

/-- Choose a low colour unused at c and unused on any triple through w.
Even the colours on currently unpainted triples may be excluded. -/
theorem reserve444 (lin : Linear Q) (pair : ({c,w} : Line) ∈ Q) (cw : c ≠ w)
    (small : (NineSplit.through G c).card ≤ 3) (f : Line → Fin 13) :
    ∃ i : Fin 13, i.val < 9 ∧ (∀ L ∈ G, c ∈ L → f L ≠ i) ∧
      ∀ L ∈ tri Q, w ∈ L → f L ≠ i := by
  have bound : degree Q w ≤ 5 := by
    by_cases hw : 0 < degree Q w
    · have h := Regular.pairs_bound lin w hw
      have pos : 0 < (EFLFan.atPt (Regular.pairs Q) w).card :=
        card_pos.mpr ⟨{c,w},mem_filter.mpr ⟨mem_filter.mpr ⟨pair,card_pair cw⟩,by simp⟩⟩
      omega
    omega
  let I := (univ : Line).filter (fun x => x.val < 9)
  let A := NineSplit.through G c
  let B := NineSplit.through (tri Q) w
  have all : I.card = 9 := by decide +kernel
  have b : B.card ≤ 5 := bound
  have a : A.card ≤ 3 := small
  have lt : ((A ∪ B).image f).card < I.card :=
    lt_of_le_of_lt (card_image_le.trans (card_union_le A B)) (by omega)
  obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨i,(mem_filter.mp hi).2,?_,?_⟩
  · intro L m cm e
    exact miss (mem_image.mpr ⟨L,mem_union_left _ (mem_filter.mpr ⟨m,cm⟩),e⟩)
  intro L m wm e
  exact miss (mem_image.mpr ⟨L,mem_union_right _ (mem_filter.mpr ⟨m,wm⟩),e⟩)

/-- Any conflict at w is the unique pair to erase. If none occurs, v can be
chosen arbitrarily in Y away from w. -/
theorem remove444 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (sub : G ⊆ Q) (inside : ∀ L ∈ G, L.card = 2 → L ⊆ Y)
    (size : 2 ≤ Y.card) (pf : Proper G f)
    {i : Fin 13} (clear : ∀ L ∈ tri Q, w ∈ L → f L ≠ i) :
    ∃ v ∈ Y, w ≠ v ∧ ∀ L ∈ G, w ∈ L → f L = i → L = {w,v} := by
  by_cases hit : ∃ L ∈ G, w ∈ L ∧ f L = i
  · obtain ⟨L,m,p,col⟩ := hit
    have two : L.card = 2 := by
      have h := sub m
      have ne : L.card ≠ 3 := fun e => clear L (mem_filter.mpr ⟨h,e⟩) p col
      have := cap _ h
      have := q.size _ h
      omega
    obtain ⟨v,hv⟩ := card_eq_one.mp (show (L.erase w).card = 1 by rw [card_erase_of_mem p,two])
    have hv' : v ∈ L.erase w := by rw [hv]; simp
    obtain ⟨vw,vl⟩ := mem_erase.mp hv'
    refine ⟨v,inside L m two vl,vw.symm,?_⟩
    intro M n u e
    have eq : M = L := by
      by_contra ne
      exact pf M n L m ne ⟨w,mem_inter.mpr ⟨u,p⟩⟩ (e.trans col.symm)
    rw [eq,← hv,insert_erase p]
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (Y.erase w).card by
    by_cases u : w ∈ Y
    · rw [card_erase_of_mem u]; omega
    rw [erase_eq_of_notMem u]; omega)
  obtain ⟨ne,hv⟩ := mem_erase.mp m
  exact ⟨v,hv,ne.symm,fun L l u e => (hit ⟨L,l,u,e⟩).elim⟩

theorem exchange444 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (sub : G ⊆ Q) (inside : ∀ L ∈ G, L.card = 2 → L ⊆ Y)
    (small : (NineSplit.through G c).card ≤ 3) (size : 2 ≤ Y.card)
    (wy : w ∈ Y) (cy : c ∉ Y) (pair : ({c,w} : Line) ∈ Q)
    (pf : Proper G f) (lo : ∀ L ∈ G, (f L).val < 9) :
    ∃ v ∈ Y, w ≠ v ∧ ∃ g : Line → Fin 13, Proper (insert {c,w} (G.erase {w,v})) g ∧
      ∀ L ∈ insert {c,w} (G.erase {w,v}), (g L).val < 9 := by
  have cw : c ≠ w := fun e => cy (e.symm ▸ wy)
  obtain ⟨i,il,ic,iw⟩ := reserve444 q.linear pair cw small f
  obtain ⟨v,vy,wv,only⟩ := remove444 q cap sub inside size pf iw
  let H := G.erase ({w,v} : Line)
  let U : Family := {{c,w}}
  have ok : Proper H f := fun _ h _ k => pf _ (mem_erase.mp h).2 _ (mem_erase.mp k).2
  have one : Proper U (fun _ => i) := by
    intro L l M m ne
    exact (ne ((mem_singleton.mp l).trans (mem_singleton.mp m).symm)).elim
  have free : ∀ M ∈ U, ¬ Blocks H f M i := by
    intro M m
    obtain rfl := mem_singleton.mp m
    rintro ⟨L,l,⟨x,hx⟩,eq⟩
    obtain ⟨ne,h⟩ := mem_erase.mp l
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    rcases mem_insert.mp xm with rfl | u
    · exact ic L h xl eq
    exact ne (only L h ((mem_singleton.mp u) ▸ xl) eq)
  have joined := layOK ok one free
  have eq : insert ({c,w} : Line) H = H ∪ U := by simp [U]
  refine ⟨v,vy,wv,lay H f (fun _ => i),?_,?_⟩
  · rw [eq]
    exact joined
  intro L _
  unfold lay
  split
  · next h => exact lo _ (mem_erase.mp h).2
  exact il

end EFL13M33Three.QuadNine.Walk10
