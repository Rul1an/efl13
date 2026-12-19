module
public import EFL13.M33Three.FourScan
@[expose] public section
namespace EFL13M33Three.RealPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette FourSpare Finset

def test (core : List Nat) (w : Nat) := scan 0 (paint (MaskCompletion.filled core) w)

theorem extras {core xs : List Nat} {w : Nat} (ok : test core w = true)
    {D : Family} (size : D.card ≤ 2) (sub : D ⊆ decoded xs)
    {P : Family} (lin : Linear P) (sz : ∀ L ∈ P, 2≤L.card) (inc : decoded core ⊆ P)
    (long : ∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) : Colorable P := by
  classical
  let b := paint (MaskCompletion.filled core) w
  have covers : onBook b = completion (decoded core) := by
    rw [onBook,← MaskCompletion.physical]
    exact congrArg decoded (masks _ _)
  have length : ∀ L ∈ onBook b, 2 ≤ L.card := by
    rw [covers]
    exact length_completion (fun L h => sz L (inc h))
  obtain ⟨base,proper,lists⟩ := decode_book b (valid_scan ok) length
  have spare (L : Line) (hl : L ∈ D) (c : Fin 13) (big : 11 ≤ c.val) :
      Available (onBook b) base L c := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hl)
    apply lists
    apply List.all_eq_true.mpr
    intro e he
    have h := of_decide_eq_true (List.all_eq_true.mp (limit (MaskCompletion.filled core) w) _ he)
    simp only [Bool.or_eq_true,bne_iff_ne]
    exact .inl (.inl (by omega))
  obtain ⟨A,hA⟩ : ∃ A : Line, (D.erase A).card ≤ 1 := by
    by_cases h : D.Nonempty
    · obtain ⟨A,m⟩ := h
      exact ⟨A,by rw [card_erase_of_mem m]; omega⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩
  let shade := fun L : Line => if L = A then (11 : Fin 13) else 12
  apply extend lin (B:=onBook b) (E:=D)
    (fun L h e => covers ▸ retained lin sz inc long h e) base shade proper
  · intro T h
    apply spare T h
    unfold shade
    split <;> decide
  · intro L hl M hm he
    change L ∈ D at hl
    change M ∈ D at hm
    simp only [shade] at he
    split_ifs at he with l m m
    · exact l.trans m.symm
    · contradiction
    · contradiction
    exact card_le_one.mp hA L (mem_erase.mpr ⟨l,hl⟩) M (mem_erase.mpr ⟨m,hm⟩)

def Ready (core : List Nat) :=
  ∀ t ∈ potential core, ∃ w, test (t::core) w = true

theorem ready {core : List Nat} (books : List (Nat × Nat))
    (cov : (potential core).toFinset = (books.map Prod.fst).toFinset)
    (ok : books.all (fun r => test (r.1::core) r.2) = true) : Ready core := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (cov ▸ List.mem_toFinset.mpr ht :
    t ∈ (books.map Prod.fst).toFinset))
  exact ⟨r.2,List.all_eq_true.mp ok _ hr⟩

/-- Only use a real additional triple, so the augmented core remains in P. -/
theorem use_pivot {core : List Nat} (all : Ready core) {D : Family}
    (lo : 1 ≤ D.card) (hi : D.card ≤ 3) (sub : D ⊆ decoded (potential core))
    {P : Family} (lin : Linear P) (sz : ∀ L ∈ P, 2≤L.card) (inc : decoded core ⊆ P)
    (part : D ⊆ P) (long : ∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) : Colorable P := by
  obtain ⟨T,ht⟩ := card_pos.mp lo
  obtain ⟨t,mt,rfl⟩ := mem_image.mp (sub ht)
  obtain ⟨w,ok⟩ := all t (List.mem_toFinset.mp mt)
  have cons : decoded (t::core) = insert (line t) (decoded core) := by simp [decoded]
  apply extras ok (D := D.erase (line t)) (by rw [card_erase_of_mem ht]; omega)
    ((erase_subset _ D).trans sub) lin sz (by rw [cons]; exact insert_subset (part ht) inc)
  intro L hl big
  rw [cons]
  have := long L hl big
  simp only [mem_union,mem_insert,mem_erase] at *
  tauto
end EFL13M33Three.RealPivot
