module
public import EFL13.M33Three.ReciprocalJoin
public import EFL13.M33Three.ReciprocalList
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside Outside.Regular
private theorem by_pair60 {Q : Family} (lin : Linear Q) {x y : Fin 13} (ne : x ≠ y)
    {A B : Line} (a : A ∈ Q) (b : B ∈ Q) (xa : x ∈ A) (ya : y ∈ A)
    (xb : x ∈ B) (yb : y ∈ B) : A = B := by
  by_contra diff
  exact disjoint_left.mp (punctured_disjoint lin x a b xa xb diff)
    (mem_erase.mpr ⟨ne.symm,ya⟩) (mem_erase.mpr ⟨ne.symm,yb⟩)

theorem wide_frame {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : 5 ≤ degree Q a) (db : 4 ≤ degree Q b) (dc : 4 ≤ degree Q c) :
    WideFrame Q (core Q T) (cells Q T) a b c := by
  have through_le (x : Fin 13) (xt : x ∈ T) :
      (through (core Q T) x).card + 1 ≤ degree Q x := by
    have sub : through (core Q T) x ⊆ (fan Q x).erase T := by
      intro L h
      obtain ⟨l,xl⟩ := mem_filter.mp h
      obtain ⟨mem,how⟩ := mem_filter.mp l
      obtain ⟨ne,lq⟩ := mem_erase.mp mem
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr
        ⟨lq,how.resolve_right (fun dis => disjoint_left.mp dis xl xt)⟩,xl⟩⟩
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,xt⟩)] at bound
    have pos : 0 < (fan Q x).card := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,xt⟩⟩
    change (through (core Q T) x).card ≤ (fan Q x).card - 1 at bound
    change _ ≤ (fan Q x).card
    omega
  have side (e) (he : e ∈ cells Q T) : e.1 ∈ T ∧ e.2 ∉ T := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp he).1
    exact ⟨l,mem_compl.mp r⟩
  have whereL (i) (pos : 0 < degL (cells Q T) i) : i = a ∨ i = b ∨ i = c := by
    obtain ⟨e,he⟩ := card_pos.mp pos
    obtain ⟨mem,id⟩ := mem_filter.mp he
    simpa [eq,id] using (side _ mem).1
  have lA := row_bound lin T a (by omega)
  have lB := row_bound lin T b (by omega)
  have lC := row_bound lin T c (by omega)
  refine ⟨ab,ac,bc,?_,fun L hl => cap L (mem_erase.mp (mem_filter.mp hl).1).2,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [← eq]; simp [core]
  · by_cases s : degree Q b + degree Q c ≤ 10
    · have nb := through_le b (by simp [eq])
      have nc := through_le c (by simp [eq])
      exact Or.inl (by omega)
    have m := degree_le_six lin b
    have n := degree_le_six lin c
    right
    intro i
    by_contra! h
    rcases whereL i (by omega) with rfl|rfl|rfl <;> omega
  · intro i
    by_contra! h
    rcases whereL i (by omega) with rfl|rfl|rfl <;> omega
  · intro i hi
    rcases whereL i (by omega) with rfl|rfl|rfl <;> omega
  · intro x
    have sub : ((cells Q T).filter (fun e => e.2 = x)) ⊆ T.image (fun y => (y,x)) := by
      intro e he
      obtain ⟨h,ex⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨e.1,(side _ h).1,by rw [← ex]⟩
    exact (card_le_card sub).trans (card_image_le.trans (mem_filter.mp ht).2.le)
  · rw [← eq]; exact side
  intro L hl no
  rw [← eq] at no
  have ne := (not_or.mp (mt mem_insert.mpr no)).1
  have missing : ¬ (L.card = 3 ∨ Disjoint L T) :=
    fun h => no (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,h⟩))
  obtain ⟨x,xl,xt⟩ := not_disjoint_iff.mp (not_or.mp missing).2
  have two : L.card = 2 := by have := sz _ hl; have := cap _ hl; have := (not_or.mp missing).1; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem xl,two])
  have yx := (mem_erase.mp (show y ∈ L.erase x by rw [hy];simp)).1
  have id : pair (x,y) = L := by simp only [pair]; rw [← hy,insert_erase xl]
  have yt : y ∉ T := by
    intro h
    exact ne (by_pair60 lin yx.symm hl (mem_filter.mp ht).1 xl (by rw [← id];simp [pair]) xt h)
  exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨xt,mem_compl.mpr yt⟩,id.symm ▸ hl⟩,id⟩

def NineCore (Q : Family) (T : Line) :=
  ∃ g : Line → Fin 13, (∀ L ∈ core Q T, (g L).val < 9) ∧ Proper (core Q T) g

theorem wide_finish {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {T : Line} {a b c : Fin 13} (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (dc : 4 ≤ degree Q c) (nine : NineCore Q T) : Colorable Q := by
  obtain ⟨g,lo,pg⟩ := nine
  exact joinWide (wide_frame lin sz cap h.ab h.ac h.bc h.shape h.mem da (dc.trans h.sorted.1) dc) g lo pg

theorem twenty_via_nine {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (t : count Q 3 = 20)
    (bank : ∀ T a b c, Centre60 Q T a b c →
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ allowed60 20 → NineCore Q T) :
    Colorable Q := by
  obtain ⟨T,a,b,c,h⟩ := choose60 lin (by omega)
  have bd := h.twenty t
  exact wide_finish lin sz cap h (bd.1.trans h.sorted.2) bd.2.1
    (bank T a b c h (t ▸ h.classified (by omega) (by omega)))
end EFL13M33Three.NineSplit
