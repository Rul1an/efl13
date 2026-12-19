module
public import EFL13.M33Three.FourRepairFinish
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit FourRepair Outside
variable {Q : Family} {T : Line}

set_option maxHeartbeats 600000 in
theorem finish345 {G R : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (ht : T ∈ tri Q)
    (base : Nine G) (red : SeparateLines R)
    (covered : insert T (core Q T) ⊆ G ∪ R)

    (hit : ∀ i ∈ T, ∃ Y : Line, Y ⊆ adj Q i ∧ (adj Q i).card ≤ 3 + Y.card ∧
        ∀ y ∈ Y, ({i,y} : Line) ∈ G ∪ R) : Colorable Q := by
  classical
  let D := G ∪ R
  let E := (cells Q T).filter (fun e => pair e ∉ D)
  have side (e) (h : e ∈ E) : e.1 ∈ T ∧ e.2 ∉ T := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨l,mem_compl.mp r⟩
  have lower (i) (it : i ∈ T) : degL E i ≤ 3 := by

    obtain ⟨Y,inc,le,used⟩ := hit i it
    have sub : (E.filter (fun e => e.1 = i)) ⊆ (adj Q i \ Y).image (fun y => (i,y)) := by
      rintro ⟨j,y⟩ h
      obtain ⟨m,e⟩ := mem_filter.mp h
      change j = i at e
      subst j
      obtain ⟨cell,no⟩ := mem_filter.mp m
      have n : i ≠ y := by
        intro same
        have yt : y ∉ T := (side _ m).2
        exact yt (same ▸ it)
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨adj_iff.mpr ⟨n,(mem_filter.mp cell).2⟩,
        fun hy => no (used y hy)⟩,rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_sdiff_of_subset inc]
    omega
  have right (x) : degR E x ≤ 3 := by
    have sub : (E.filter (fun e => e.2 = x)) ⊆ T.image (fun y => (y,x)) := by
      intro e he
      obtain ⟨h,ex⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨e.1,(side _ h).1,by rw [← ex]⟩
    exact (card_le_card sub).trans (card_image_le.trans (mem_filter.mp ht).2.le)
  let cols : Line := {9,10,11}
  have size : cols.card = 3 := by decide
  obtain ⟨k,good,pk⟩ := list_edge_colouring E (fun _ => cols) (by
    intro e he
    rw [size]
    exact max_le (lower e.1 (side e he).1) (right e.2))
  obtain ⟨f,pf,lowF⟩ := join_ready base red
  have mixed (L) (hl : L ∈ D) (e) (he : e ∈ E) : f L ≠ k e := by
    have h := good e he
    simp only [cols,mem_insert,mem_singleton] at h
    have := lowF L hl
    omega
  have cover (L) (hl : L ∈ Q) (no : L ∉ D) : ∃ e ∈ E, pair e = L := by
    have ne : L ≠ T := fun e => no (covered (by rw [e];simp))
    have missing : ¬ (L.card = 3 ∨ Disjoint L T) :=
      fun h => no (covered (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,h⟩)))
    obtain ⟨x,xl,xt⟩ := not_disjoint_iff.mp (not_or.mp missing).2
    have two : L.card = 2 := by have := sz _ hl; have := cap _ hl; have := (not_or.mp missing).1; omega
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem xl,two])
    have yx := (mem_erase.mp (show y ∈ L.erase x by rw [hy];simp)).1
    have id : pair (x,y) = L := by simp only [pair]; rw [← hy,insert_erase xl]
    have yt := excluded lin (show y ∈ adj Q x from adj_iff.mpr ⟨yx.symm,by change pair (x,y) ∈ Q; rwa [id]⟩) ht xt
    exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨xt,mem_compl.mpr yt⟩,
      id.symm ▸ hl⟩,fun h => no (id ▸ h)⟩,id⟩
  have localPair (e) (he : e ∈ E) (t) (ht : t ∈ E) (meet : (pair e ∩ pair t).Nonempty) :
      e.1 = t.1 ∨ e.2 = t.2 := by
    obtain ⟨i,hi⟩ := meet
    have left := side _ he
    have right := side _ ht
    simp only [pair,mem_inter,mem_insert,mem_singleton] at hi
    grind
  let cell (L : ↥Q) (no : L.val ∉ D) := (cover L.val L.property no).choose
  have valid (L : ↥Q) (no : L.val ∉ D) : cell L no ∈ E ∧ pair (cell L no) = L.val :=
    (cover L.val L.property no).choose_spec
  let colour (L : ↥Q) := if hn : L.val ∈ D then f L.val else k (cell L hn)
  refine ⟨colour,?_⟩
  intro L M ne meet
  obtain ⟨i,il,im⟩ := meet
  have cross : (L.val ∩ M.val).Nonempty := ⟨i,mem_inter.mpr ⟨il,im⟩⟩
  unfold colour
  split <;> split
  · next l m => exact pf _ l _ m (fun eq => ne (Subtype.ext eq)) cross
  · next l m => exact mixed _ l _ (valid M m).1
  · next l m => exact (mixed _ m _ (valid L l).1).symm
  next l m =>
    obtain ⟨hl,el⟩ := valid L l
    obtain ⟨hm,em⟩ := valid M m
    apply pk _ hl _ hm
    · intro same
      exact ne (Subtype.ext (el.symm.trans ((congrArg pair same).trans em)))
    exact localPair _ hl _ hm (by rwa [el,em])
end EFL13M33Three.Tri345
