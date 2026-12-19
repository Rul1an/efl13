module
public import EFL13.BKWResult
public import EFL13.M33Three.SevenCut
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry Finset BKW

abbrev Cell := Fin 13 × Fin 13

theorem pick (E : Finset Cell) (i : Fin 13) (D : Line) (small : D.card ≤ 3) :
    ∃ x ∉ D, degL E i = 4 → (i,x) ∈ E := by
  by_cases high : degL E i = 4
  · by_contra! h
    let row := E.filter (fun e => e.1 = i)
    have inc : row ⊆ D.image (fun x => (i,x)) := by
      rintro ⟨j,y⟩ hy
      obtain ⟨mem,eq⟩ := mem_filter.mp hy
      change j = i at eq
      subst j
      exact mem_image.mpr ⟨y,by by_contra no; exact (h y no).2 mem,rfl⟩
    have le : degL E i ≤ D.card := (card_le_card inc).trans card_image_le
    omega
  have large : D ≠ univ := by intro e; rw [e,card_univ,Fintype.card_fin] at small; omega
  have missing : ∃ x, x ∉ D := by
    by_contra! h
    exact large (eq_univ_iff_forall.mpr h)
  obtain ⟨x,hx⟩ := missing
  exact ⟨x,hx,fun h => (high h).elim⟩

theorem reserve (E : Finset Cell) {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (D : Line) (small : D.card ≤ 2)
    (le : ∀ i, degL E i ≤ 4) (high : ∀ i, degL E i = 4 → i = b ∨ i = c)
    (right : ∀ x, degR E x ≤ 3) :
    ∃ f : Cell → Fin 13, (∀ e ∈ E, 9 ≤ (f e).val) ∧
      (∀ e ∈ E, f e = 12 → e.1 ≠ a ∧ e.2 ∉ D) ∧
      ∀ e ∈ E, ∀ t ∈ E, e ≠ t → (e.1 = t.1 ∨ e.2 = t.2) → f e ≠ f t := by
  obtain ⟨y,yd,ey⟩ := pick E b D (by omega)
  obtain ⟨z,zd,ez⟩ := pick E c (insert y D) (by have := card_insert_le y D; omega)
  have zy := (not_or.mp (mt mem_insert.mpr zd)).1
  have zn := (not_or.mp (mt mem_insert.mpr zd)).2
  let S : Finset Cell := {(b,y),(c,z)}
  let F := E \ S
  have hit (i) (eq : degL E i = 4) : ∃ t ∈ E, t ∈ S ∧ t.1 = i := by
    rcases high i eq with rfl|rfl
    · exact ⟨_,ey eq,by simp [S],rfl⟩
    · exact ⟨_,ez eq,by simp [S],rfl⟩
  have bound (i) : degL F i ≤ 3 := by
    have sub : F.filter (fun t => t.1 = i) ⊆ E.filter (fun t => t.1 = i) :=
      filter_subset_filter _ sdiff_subset
    have n : degL F i ≤ degL E i := card_le_card sub
    have m := le i
    by_cases h : degL E i = 4
    · obtain ⟨t,ht,st,eq⟩ := hit i h
      have strict : degL F i < degL E i := card_lt_card ⟨sub,fun back =>
        (mem_sdiff.mp (mem_filter.mp (back (mem_filter.mpr ⟨ht,eq⟩))).1).2 st⟩
      omega
    omega
  let L : Finset (Fin 13) := {9,10,11}
  have size : L.card = 3 := by decide
  obtain ⟨g,good,sep⟩ := list_edge_colouring F (fun _ => L) (by
    intro e _
    rw [size]
    exact max_le (bound _) ((card_le_card (filter_subset_filter _ (show F ⊆ E from sdiff_subset))).trans (right _)))
  let f (e : Cell) := if e ∈ S then (12 : Fin 13) else g e
  have low (e) (he : e ∈ E) (no : e ∉ S) : 9 ≤ (g e).val ∧ g e ≠ 12 := by
    have ha := good e (mem_sdiff.mpr ⟨he,no⟩)
    simp only [L,mem_insert,mem_singleton] at ha
    omega
  refine ⟨f,?_,?_,?_⟩
  · intro e he
    by_cases h : e ∈ S
    · simp [f,h]
    simpa [f,h] using (low _ he h).1
  · intro e he h
    have hs : e ∈ S := by
      by_contra no
      exact (low _ he no).2 (by simpa [f,no] using h)
    simp only [S,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact ⟨ab.symm,yd⟩
    · exact ⟨ac.symm,zn⟩
  intro e he t ht ne touch
  by_cases x : e ∈ S <;> by_cases y' : t ∈ S
  · simp only [S,mem_insert,mem_singleton] at x y'
    rcases x with rfl|rfl <;> rcases y' with rfl|rfl <;> grind
  · simpa [f,x,y'] using (low _ ht y').2.symm
  · simpa [f,x,y'] using (low _ he x).2
  simpa [f,x,y'] using sep e (mem_sdiff.mpr ⟨he,x⟩) t (mem_sdiff.mpr ⟨ht,y'⟩) ne touch
end EFL13M33Three.NineSplit
