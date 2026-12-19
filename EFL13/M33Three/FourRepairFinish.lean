module
public import EFL13.M33Three.FourRepairCount
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

def Nine (G : Family) :=
  ∃ f : Line → Fin 13, (∀ L ∈ G, (f L).val < 9) ∧ Proper G f

def SeparateLines (R : Family) := ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M

theorem join_ready {G R : Family} (base : Nine G) (red : SeparateLines R) :
    ∃ f : Line → Fin 13, Proper (G ∪ R) f ∧ ∀ L ∈ G ∪ R, (f L).val < 9 ∨ f L = 12 := by
  obtain ⟨g,lo,pg⟩ := base
  let f (L : Line) := if L ∈ R then (12 : Fin 13) else g L
  have sm (L) (hl : L ∈ G ∪ R) (n : L ∉ R) : (f L).val < 9 := by
    simpa [f,n] using lo L ((mem_union.mp hl).resolve_right n)
  have hi (L) (h : L ∈ R) : f L = 12 := by simp [f,h]
  refine ⟨f,?_,?_⟩
  · intro L hl M hm ne hit
    by_cases l : L ∈ R
    · by_cases m : M ∈ R
      · obtain ⟨i,ii⟩ := hit
        exact (disjoint_left.mp (red L l M m ne) (mem_inter.mp ii).1 (mem_inter.mp ii).2).elim
      have := sm M hm m
      rw [hi L l]; omega
    by_cases m : M ∈ R
    · have := sm L hl l
      rw [hi M m]; omega
    simpa only [f,ite_eq_right l,ite_eq_right m] using
      pg L ((mem_union.mp hl).resolve_right l) M ((mem_union.mp hm).resolve_right m) ne hit
  intro L h
  by_cases l : L ∈ R
  · exact Or.inr (hi L l)
  exact Or.inl (sm L h l)

set_option maxHeartbeats 600000 in
theorem finish {G R : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (ht : T ∈ tri Q)
    (deg : ∀ i ∈ T, degree Q i = 4)
    (base : Nine G) (red : SeparateLines R)
    (covered : insert T (core Q T) ⊆ G ∪ R)
    (hit : ∀ i ∈ T, ∃ y ∈ adj Q i, ({i,y} : Line) ∈ G ∪ R) : Colorable Q := by
  classical
  let D := G ∪ R
  let E := (cells Q T).filter (fun e => pair e ∉ D)
  have side (e) (h : e ∈ E) : e.1 ∈ T ∧ e.2 ∉ T := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨l,mem_compl.mp r⟩
  have lower (i) (it : i ∈ T) : degL E i ≤ 3 := by
    have d := deg i it
    have bd := row_bound lin T i (by omega)
    rw [d] at bd
    obtain ⟨y,hy,inD⟩ := hit i it
    have cell : (i,y) ∈ cells Q T :=
      mem_filter.mpr ⟨mem_product.mpr ⟨it,mem_compl.mpr (excluded lin hy ht it)⟩,(adj_iff.mp hy).2⟩
    have strict : degL E i < degL (cells Q T) i := card_lt_card
      ⟨filter_subset_filter _ (filter_subset _ _),fun back =>
        (mem_filter.mp (mem_filter.mp (back (mem_filter.mpr ⟨cell,rfl⟩))).1).2 inD⟩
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
end EFL13M33Three.FourRepair
