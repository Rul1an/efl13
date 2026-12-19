module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLFisher
open Finset
variable {n : ℕ}

abbrev Line (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Line n)

def Linear (F : Family n) : Prop := ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1

def Intersecting (F : Family n) : Prop := ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).Nonempty

def Colorable (F : Family n) : Prop :=
  ∃ c : ↥F → Fin n, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M

private theorem unique_line {F : Family n} (lin : Linear F) {A B : Line n}
    (a : A ∈ F) (b : B ∈ F) {x y : Fin n} (ne : x ≠ y)
    (ax : x ∈ A) (ay : y ∈ A) (bx : x ∈ B) (by' : y ∈ B) : A = B := by
  by_contra h
  exact ne (card_le_one.mp (lin A a B b h) x (mem_inter.mpr ⟨ax,bx⟩) y (mem_inter.mpr ⟨ay,by'⟩))

private theorem pencil {F : Family n} (lin : Linear F) (size : ∀ L ∈ F, 2 ≤ L.card)
    (p : Fin n) (common : ∀ L ∈ F, p ∈ L) : F.card ≤ n := by
  have other (L : ↥F) : ∃ y ∈ L.val, y ≠ p := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (size _ L.property)
    by_cases h : x = p
    · exact ⟨y,hy,fun eq => ne (h.trans eq.symm)⟩
    · exact ⟨x,hx,h⟩
  choose pick member diff using other
  have inject : Function.Injective pick := by
    intro L M eq
    exact Subtype.ext (unique_line lin L.property M.property (diff L) (member L)
      (common _ L.property) (eq ▸ member M) (common _ M.property))
  simpa using Fintype.card_le_of_injective pick inject

def star (F : Family n) (x : Fin n) := F.filter fun L => x ∈ L

private theorem degree_le {F : Family n} (lin : Linear F) (cross : Intersecting F)
    (x : Fin n) (B : Line n) (hB : B ∈ F) (outside : x ∉ B) : (star F x).card ≤ B.card := by
  have witness (A : ↥(star F x)) : ∃ y : ↥B, y.val ∈ A.val := by
    obtain ⟨hA,hx⟩ := mem_filter.mp A.property
    have ne : A.val ≠ B := fun eq => outside (eq ▸ hx)
    obtain ⟨y,hy⟩ := cross _ hA _ hB ne
    exact ⟨⟨y,(mem_inter.mp hy).2⟩,(mem_inter.mp hy).1⟩
  choose pick member using witness
  have inject : Function.Injective pick := by
    intro A C eq
    obtain ⟨hA,hxA⟩ := mem_filter.mp A.property
    obtain ⟨hC,hxC⟩ := mem_filter.mp C.property
    have xy : x ≠ (pick A).val := fun e => outside (e ▸ (pick A).property)
    apply Subtype.ext
    exact unique_line lin hA hC xy hxA (member A) hxC (eq ▸ member C)
  simpa using Fintype.card_le_of_injective pick inject

private theorem incidence (F : Family n) :
    ∑ x : Fin n, (star F x).card = ∑ L ∈ F, L.card := by
  classical
  have eq (L : Line n) : L = univ.filter (fun x => x ∈ L) := by ext; simp
  conv_rhs => arg 2; intro L; rw [eq L]
  simp only [star, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

/-- For too many lines, assign each point a distinct nonincident line. -/
private theorem nonincident {F : Family n} (lin : Linear F) (many : n < F.card)
    (miss : ∀ x : Fin n, ∃ L ∈ F, x ∉ L) :
    ∃ f : Fin n → Line n, Function.Injective f ∧ ∀ x, f x ∈ F ∧ x ∉ f x := by
  classical
  let choices (x : Fin n) := F.filter (fun L => x ∉ L)
  suffices hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion choices).card by
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
    exact ⟨f,inj,fun x => mem_filter.mp (hf x)⟩
  intro s
  by_cases small : s.card ≤ 1
  · by_cases emp : s.Nonempty
    · obtain ⟨x,hx⟩ := emp
      obtain ⟨L,hL,hn⟩ := miss x
      have pos : 0 < (s.biUnion choices).card := card_pos.mpr
        ⟨L,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hL,hn⟩⟩⟩
      omega
    · simp [not_nonempty_iff_eq_empty.mp emp]
  · obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (by omega : 1 < s.card)
    let available := s.biUnion choices
    let bad := F \ available
    have contained {A : Line n} (hA : A ∈ bad) : ∀ u ∈ s, u ∈ A := by
      obtain ⟨old,unavailable⟩ := mem_sdiff.mp hA
      intro u hu
      by_contra h
      exact unavailable (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨old,h⟩⟩)
    have one : bad.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
      unique_line lin (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1 xy
        (contained hA x hx) (contained hA y hy) (contained hB x hx) (contained hB y hy))
    have cover : F ⊆ available ∪ bad := by
      intro L h
      by_cases good : L ∈ available
      · exact mem_union_left _ good
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,good⟩)
    have total := (card_le_card cover).trans (card_union_le _ _)
    have sn : s.card ≤ n := by simpa using card_le_univ s
    change s.card ≤ available.card
    omega

/-- Dual de Bruijn–Erdős bound for arbitrary nontrivial line sizes. -/
theorem fisher (F : Family n) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (cross : Intersecting F) : F.card ≤ n := by
  classical
  by_cases c : ∃ p, ∀ L ∈ F, p ∈ L
  · obtain ⟨p,hp⟩ := c
    exact pencil lin size p hp
  by_contra! many
  push Not at c
  obtain ⟨f,inj,hf⟩ := nonincident lin many c
  let used := (univ : Finset (Fin n)).image f
  have sub : used ⊆ F := by
    intro L hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact (hf x).1
  have un : used.card = n := by simp [used,card_image_of_injective _ inj]
  have unused : ∃ B ∈ F, B ∉ used := by
    by_contra! wrong
    have := card_le_card wrong
    omega
  obtain ⟨B,hB,absent⟩ := unused
  have less : (∑ A ∈ used, A.card) < ∑ A ∈ F, A.card :=
    sum_lt_sum_of_subset (f := fun A : Line n => A.card) sub hB absent
      (by have := size B hB; omega) (fun _ _ _ => Nat.zero_le _)
  have bound : (∑ x : Fin n, (star F x).card) ≤ ∑ x : Fin n, (f x).card :=
    sum_le_sum fun x _ => degree_le lin cross x _ (hf x).1 (hf x).2
  have reindex : (∑ A ∈ used, A.card) = ∑ x : Fin n, (f x).card :=
    sum_image (fun _ _ _ _ eq => inj eq)
  rw [incidence] at bound
  omega

theorem disjoint_pair (F : Family n) (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (many : n < F.card) : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ Disjoint A B := by
  classical
  by_contra! no
  apply (Nat.not_le.mpr many) (fisher F size lin ?_)
  intro A hA B hB ne
  exact not_disjoint_iff_nonempty_inter.mp (no A hA B hB ne)

/-- Color each fiber of a representative map with the color of its representative. -/
theorem color_of_groups (F D : Family n) (rep : Line n → Line n) (sub : D ⊆ F)
    (target : ∀ L ∈ D, rep L ∈ F \ D)
    (compat : ∀ L ∈ D, ∀ M ∈ D, L ≠ M → rep L = rep M → Disjoint L M)
    (separate : ∀ L ∈ D, Disjoint L (rep L))
    (budget : F.card ≤ n+D.card) : Colorable F := by
  classical
  let G := F \ D
  have enough : G.card ≤ n := by
    have := card_sdiff_add_card_eq_card sub
    change (F \ D).card ≤ n
    omega
  obtain ⟨palette⟩ : Nonempty (↥G ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let key (L : ↥F) : ↥G := if h : L.val ∈ D then ⟨rep L.val,target _ h⟩
    else ⟨L.val,mem_sdiff.mpr ⟨L.property,h⟩⟩
  refine ⟨fun L => palette (key L), ?_⟩
  rintro A B ne ⟨x,hxA,hxB⟩ heq
  have same := congrArg Subtype.val (palette.injective heq)
  by_cases a : A.val ∈ D <;> by_cases b : B.val ∈ D
  · have eq : rep A.val = rep B.val := by simpa [key,a,b] using same
    exact disjoint_left.mp (compat _ a _ b (fun e => ne (Subtype.ext e)) eq) hxA hxB
  · have eq : rep A.val = B.val := by simpa [key,a,b] using same
    exact disjoint_left.mp (separate _ a) hxA (eq ▸ hxB)
  · have eq : A.val = rep B.val := by simpa [key,a,b] using same
    exact disjoint_left.mp (separate _ b) hxB (eq ▸ hxA)
  · exact ne (Subtype.ext (by simpa [key,a,b] using same))

/-- An injective pairing of removed lines with disjoint retained lines saves one color per pair. -/
theorem color_of_matching (F D : Family n) (rep : Line n → Line n) (sub : D ⊆ F)
    (target : ∀ L ∈ D, rep L ∈ F \ D) (inj : Set.InjOn rep (D : Set (Line n)))
    (separate : ∀ L ∈ D, Disjoint L (rep L)) (budget : F.card ≤ n+D.card) : Colorable F :=
  color_of_groups F D rep sub target
    (fun _ hl _ hm ne eq => (ne (inj hl hm eq)).elim) separate budget

theorem color_of_le (F : Family n) (few : F.card ≤ n) : Colorable F := by
  obtain ⟨c⟩ : Nonempty (↥F ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  exact ⟨c,fun _ _ h _ eq => h (c.injective eq)⟩

/-- All orders, including zero, and no completion assumption. -/
theorem color_succ (F : Family n) (size : ∀ L ∈ F, 2 ≤ L.card)
    (lin : Linear F) (bound : F.card ≤ n+1) : Colorable F := by
  classical
  by_cases h : F.card ≤ n
  · exact color_of_le F h
  obtain ⟨A,hA,B,hB,ne,dis⟩ := disjoint_pair F size lin (by omega)
  apply color_of_matching F {A} (fun _ => B) (singleton_subset_iff.mpr hA)
  · intro _ _
    exact mem_sdiff.mpr ⟨hB,by simpa using ne.symm⟩
  · intro X hX Y hY _
    exact (mem_singleton.mp hX).trans (mem_singleton.mp hY).symm
  · intro L hl
    simpa [mem_singleton.mp hl] using dis
  · simpa using bound


/-- Remove two lines with chosen representatives. Equal representatives are allowed
when the two removed lines are themselves disjoint. -/
private theorem two_savings {F : Family n} {A B C D : Line n}
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hD : D ∈ F)
    (ac : A ≠ C) (ab : A ≠ B) (cb : C ≠ B) (ad : A ≠ D) (cd : C ≠ D)
    (p : Disjoint A B) (q : Disjoint C D) (triangle : B = D → Disjoint A C)
    (budget : F.card ≤ n+2) : Colorable F := by
  classical
  let rep (L : Line n) := if L = A then B else D
  apply color_of_groups F {A,C} rep (insert_subset hA (singleton_subset_iff.mpr hC))
  · intro L hl
    rcases mem_insert.mp hl with rfl | hl
    · simpa [rep,ab.symm,cb.symm] using hB
    · obtain rfl := mem_singleton.mp hl
      simpa [rep,ac.symm,ad.symm,cd.symm] using hD
  · intro L hl M hm ne same
    have choices {K : Line n} (inside : K ∈ ({A,C} : Family n)) : K=A ∨ K=C := by simpa using inside
    rcases choices hl with rfl | rfl <;> rcases choices hm with rfl | rfl
    · exact (ne rfl).elim
    · exact triangle (by simpa [rep,ac.symm] using same)
    · exact (triangle (by simpa [rep,ac.symm] using same.symm)).symm
    · exact (ne rfl).elim
  · intro L hl
    rcases mem_insert.mp hl with rfl | hl
    · simpa [rep] using p
    · obtain rfl := mem_singleton.mp hl
      simpa [rep,ac.symm] using q
  · simpa [ac] using budget

/-- If no pair of disjoint lines remains outside A,B, every disjoint pair
found after deleting B must use A. -/
private theorem neighbor {F : Family n} (size : ∀ L ∈ F, 2 ≤ L.card) (lin : Linear F)
    (large : n+1 < F.card) (A B : Line n) (hB : B ∈ F)
    (none : ∀ C ∈ F, ∀ D ∈ F, C ≠ A → C ≠ B → D ≠ A → D ≠ B → C ≠ D → ¬ Disjoint C D) :
    ∃ C ∈ F, C ≠ A ∧ C ≠ B ∧ Disjoint A C := by
  have many : n < (F.erase B).card := by rw [card_erase_of_mem hB]; omega
  obtain ⟨C,hC,D,hD,cd,p⟩ := disjoint_pair (F.erase B)
    (fun L hl => size _ (mem_erase.mp hl).2)
    (fun L hl M hm => lin L (mem_erase.mp hl).2 M (mem_erase.mp hm).2) many
  obtain ⟨cb,hc⟩ := mem_erase.mp hC
  obtain ⟨db,hd⟩ := mem_erase.mp hD
  by_cases ca : C = A
  · subst C; exact ⟨D,hd,cd.symm,db,p⟩
  by_cases da : D = A
  · subst D; exact ⟨C,hc,cd,cb,p.symm⟩
  exact (none C hc D hd ca cb da db cd p).elim

/-- Two surplus lines can always be saved by two disjoint pairs or one disjoint triple. -/
theorem color_add_two (F : Family n) (size : ∀ L ∈ F, 2 ≤ L.card)
    (lin : Linear F) (bound : F.card ≤ n+2) : Colorable F := by
  classical
  by_cases h : F.card ≤ n+1
  · exact color_succ F size lin h
  have large : n+1 < F.card := by omega
  obtain ⟨A,hA,B,hB,ab,p⟩ := disjoint_pair F size lin (by omega)
  by_cases extra : ∃ C ∈ F, ∃ D ∈ F, C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B ∧ C ≠ D ∧ Disjoint C D
  · obtain ⟨C,hC,D,hD,ca,cb,da,db,cd,q⟩ := extra
    exact two_savings hA hB hC hD ca.symm ab cb da.symm cd p q (fun e => (db e.symm).elim) bound
  push Not at extra
  obtain ⟨C,hC,ca,cb,q⟩ := neighbor size lin large A B hB extra
  obtain ⟨D,hD,db,da,r⟩ := neighbor size lin large B A hA
    (fun C hc D hd cb ca db da => extra C hc D hd ca cb da db)
  by_cases cd : C = D
  · subst D
    exact two_savings hA hC hB hC ab ca.symm cb.symm ca.symm cb.symm q r (fun _ => p) bound
  · exact two_savings hA hC hB hD ab ca.symm cb.symm da.symm db.symm q r
      (fun eq => (cd eq).elim) bound

end EFLFisher
