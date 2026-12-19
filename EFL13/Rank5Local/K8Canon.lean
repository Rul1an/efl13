module
public import EFL13.Rank5Local.K8LightHall
public import EFL13.Rank5Local.K8Twelve
public import EFL13.Rank5Local.K8ThreeActive
@[expose] public section

namespace EFLK8Canon
open Finset EFLK8Twelve

abbrev Cls := Fin 3 × Fin 4

/-- Punten op de paren van eigenaar j. -/
def cov (own : Fin 28 → Option (Fin 3)) (j : Fin 3) : Finset (Fin 8) :=
  (univ.filter (fun i => own i = some j)).biUnion ends

/-- Welke kruisparen bestaan: een gebruikt anker alleen buiten zijn eigen paren,
de twee ongebruikte ankers overal. -/
def isCross (own : Fin 28 → Option (Fin 3)) (e : (Fin 3 ⊕ Fin 2) × Fin 8) : Prop :=
  Sum.elim (fun j => e.2 ∉ cov own j) (fun _ => True) e.1

def code (c : Cls) : Fin 13 := ⟨1 + 4 * c.1.val + c.2.val, by have := c.1.isLt; have := c.2.isLt; omega⟩

theorem codeInj : Function.Injective code := by decide +kernel
theorem codeNZ : ∀ c, code c ≠ 0 := by decide +kernel
theorem twoEnds : ∀ i : Fin 28, (ends i).card = 2 := by decide +kernel
theorem f0disj : ∀ i ∈ F0, ∀ j ∈ F0, i ≠ j → Disjoint (ends i) (ends j) := by decide +kernel

private theorem other_three (r : Fin 3 → Nat) (l : Fin 3) (one : r l = 1)
    (cap : ∀ j, r j ≤ 4) (total : 8 ≤ ∑ j, r j)
    (j : Fin 3) (ne : j ≠ l) : 3 ≤ r j := by
  rw [Fin.sum_univ_three] at total
  have t0 := cap 0
  have t1 := cap 1
  have t2 := cap 2
  have values : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases values l with rfl | rfl | rfl <;> rcases values j with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | omega

theorem canonical_all (own : Fin 28 → Option (Fin 3))
    (free : ∀ i ∈ F0, own i = none)
    (disj : ∀ i j a, i ≠ j → own i = some a → own j = some a → Disjoint (ends i) (ends j))
    (used : ∀ a, 1 ≤ (univ.filter (fun i => own i = some a)).card)
    (total : 8 ≤ ∑ a, (univ.filter (fun i => own i = some a)).card) :
    ∃ (f : Fin 28 → Fin 13) (h : (Fin 3 ⊕ Fin 2) × Fin 8 → Fin 13),
      (∀ i ∈ F0, f i = 0) ∧
      (∀ i, own i ≠ none → f i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ Disjoint (ends i) (ends j) → f i ≠ f j) ∧
      (∀ i j a, i ≠ j → own i = some a → own j = some a → f i ≠ f j) ∧
      (∀ e, h e ≠ 0) ∧
      (∀ e, isCross own e → ∀ i, e.2 ∈ ends i → h e ≠ f i) ∧
      (∀ j x, x ∉ cov own j → ∀ i, own i = some j → h (Sum.inl j, x) ≠ f i) ∧
      (∀ e d, isCross own e → isCross own d → e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → h e ≠ h d) := by
  classical
  obtain ⟨p, hcross, hrain, hcover, huniq, hLR, hblock⟩ := twelve own disj
  -- klasse van elk paar buiten F₀
  have ex : ∀ i : Fin 28, ∃ c : Cls, i ∉ F0 → i = L c.1 c.2 ∨ i = R c.1 (p c.1 c.2) := by
    intro i
    by_cases hi : i ∈ F0
    · exact ⟨(0, 0), fun h => (h hi).elim⟩
    · obtain ⟨k, x, hk⟩ := hcover i hi
      exact ⟨(k, x), fun _ => hk⟩
  choose cls hcls using ex
  have notF0 (i : Fin 28) (a : Fin 3) (ha : own i = some a) : i ∉ F0 := by
    intro hi; rw [free i hi] at ha; cases ha
  -- twee verschillende paren in dezelfde klasse zijn precies L c en R c
  have same (i j : Fin 28) (hi : i ∉ F0) (hj : j ∉ F0) (ne : i ≠ j) (e : cls i = cls j) :
      (i = L (cls i).1 (cls i).2 ∧ j = R (cls i).1 (p (cls i).1 (cls i).2)) ∨
      (i = R (cls i).1 (p (cls i).1 (cls i).2) ∧ j = L (cls i).1 (cls i).2) := by
    have hj' := hcls j hj
    rw [← e] at hj'
    rcases hcls i hi with h1 | h1 <;> rcases hj' with h2 | h2
    · exact (ne (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (ne (h1.trans h2.symm)).elim
  have sameDisj (i j : Fin 28) (hi : i ∉ F0) (hj : j ∉ F0) (ne : i ≠ j) (e : cls i = cls j) :
      Disjoint (ends i) (ends j) := by
    rcases same i j hi hj ne e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hcross _ _
    · rw [h1, h2]; exact (hcross _ _).symm
  have sameRain (i j : Fin 28) (a : Fin 3) (ne : i ≠ j) (ha : own i = some a)
      (hb : own j = some a) : cls i ≠ cls j := by
    intro e
    rcases same i j (notF0 i a ha) (notF0 j a hb) ne e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb; exact hrain _ _ a ha hb
    · rw [h1] at ha; rw [h2] at hb; exact hrain _ _ a hb ha
  -- concrete pts, tri en de telhypothesen
  obtain ⟨pts, hpts⟩ : ∃ pts : Cls → Finset (Fin 8),
      ∀ c, pts c = ends (L c.1 c.2) ∪ ends (R c.1 (p c.1 c.2)) := ⟨_, fun _ => rfl⟩
  have inPts (i : Fin 28) (hi : i ∉ F0) : ends i ⊆ pts (cls i) := by
    rw [hpts]
    rcases hcls i hi with h1 | h1
    · rw [← h1]; exact subset_union_left
    · rw [← h1]; exact subset_union_right
  obtain ⟨tri, htri⟩ : ∃ tri : Fin 3 → Finset Cls,
      ∀ j, tri j = (univ.filter (fun i => own i = some j)).image cls := ⟨_, fun _ => rfl⟩
  have triCard (j : Fin 3) : (tri j).card = (univ.filter (fun i => own i = some j)).card := by
    rw [htri]
    apply card_image_of_injOn
    intro i hi i' hi' e
    by_contra ne
    exact sameRain i i' j ne (mem_filter.mp hi).2 (mem_filter.mp hi').2 e
  have size (j : Fin 3) : (cov own j).card = 2 * (tri j).card := by
    have dis : ((univ.filter (fun i => own i = some j) : Finset (Fin 28)) : Set (Fin 28)).PairwiseDisjoint ends := by
      intro a ha b hb ne
      exact disj a b j ne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    rw [cov, card_biUnion dis, sum_congr rfl (fun i _ => twoEnds i), sum_const, smul_eq_mul,
      triCard, mul_comm]
  have pos (j : Fin 3) : 1 ≤ (tri j).card := by rw [triCard]; exact used j
  have total' : 8 ≤ ∑ j, (tri j).card := by
    rw [sum_congr rfl (fun j _ => triCard j)]; exact total
  have four (c : Cls) : (univ.filter (fun v => v ∉ pts c)).card ≤ 4 := by
    have pc : (pts c).card = 4 := by
      rw [hpts, card_union_of_disjoint (hcross _ _), twoEnds, twoEnds]
    have e : univ.filter (fun v => v ∉ pts c) = univ \ pts c := by ext; simp
    have s := card_sdiff_add_card_eq_card (subset_univ (pts c))
    rw [card_univ, Fintype.card_fin] at s
    rw [e]; omega
  have miss6 (v : Fin 8) : (univ.filter (fun c : Cls => v ∉ pts c)).card = 6 := by
    have per (k : Fin 3) : (∑ x : Fin 4, if v ∉ pts (k, x) then 1 else 0) = 2 := by
      rw [← card_filter]
      have hb := hblock v k
      have e : univ.filter (fun x : Fin 4 => v ∈ pts (k, x)) =
          univ.filter (fun x => v ∈ ends (L k x) ∨ v ∈ ends (R k (p k x))) := by
        ext x; simp [hpts]
      have sp : (univ.filter (fun x : Fin 4 => v ∈ pts (k, x))).card +
          (univ.filter (fun x : Fin 4 => ¬ v ∈ pts (k, x))).card = 4 := by
        calc _ = (univ : Finset (Fin 4)).card := card_filter_add_card_filter_not _
             _ = 4 := by simp
      rw [e] at sp
      omega
    rw [card_filter, Fintype.sum_prod_type, sum_congr rfl (fun k _ => per k)]
    simp
  -- kruiskleuren
  have choices : ∃ (col : Fin 3 × Fin 8 → Cls) (σ τ : Fin 8 → Cls),
      (∀ j x, x ∉ cov own j → x ∉ pts (col (j, x)) ∧ col (j, x) ∉ tri j) ∧
      (∀ j x y, x ∉ cov own j → y ∉ cov own j → x ≠ y → col (j, x) ≠ col (j, y)) ∧
      (∀ j j' x, x ∉ cov own j → x ∉ cov own j' → j ≠ j' → col (j, x) ≠ col (j', x)) ∧
      Function.Injective σ ∧ Function.Injective τ ∧
      (∀ x, x ∉ pts (σ x) ∧ x ∉ pts (τ x) ∧ σ x ≠ τ x) ∧
      (∀ x j, x ∉ cov own j → σ x ≠ col (j, x) ∧ τ x ≠ col (j, x)) := by
    by_cases heavy : ∀ j, 2 ≤ (tri j).card
    · exact EFLK8CrossColours.cross_colours pts tri (cov own) miss6 four size heavy total'
    · push Not at heavy
      obtain ⟨l,hl⟩ := heavy
      have one : (tri l).card = 1 := by have := pos l; omega
      have cap (j : Fin 3) : (tri j).card ≤ 4 := by
        have b : (cov own j).card ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
        have eq := size j
        omega
      have other (j : Fin 3) (ne : j ≠ l) : 3 ≤ (tri j).card :=
        other_three _ l one cap total' j ne
      exact EFLK8CrossColours.cross_colours_light pts tri (cov own) l miss6 four size one other total'
  obtain ⟨col, σ, τ, colL, colA, colP, iσ, iτ, starP, starC⟩ := choices
  let star : Fin 2 → Fin 8 → Cls := fun b => if b = 0 then σ else τ
  have starMiss (b : Fin 2) (x : Fin 8) : x ∉ pts (star b x) := by
    fin_cases b
    · simpa [star] using (starP x).1
    · simpa [star] using (starP x).2.1
  have starCol (b : Fin 2) (j : Fin 3) (x : Fin 8) (hx : x ∉ cov own j) : star b x ≠ col (j, x) := by
    fin_cases b
    · simpa [star] using (starC x j hx).1
    · simpa [star] using (starC x j hx).2
  have starInj (b : Fin 2) : Function.Injective (star b) := by
    fin_cases b
    · simpa [star] using iσ
    · simpa [star] using iτ
  have starDiff (b b' : Fin 2) (ne : b ≠ b') (x : Fin 8) : star b x ≠ star b' x := by
    fin_cases b <;> fin_cases b'
    · exact (ne rfl).elim
    · simpa [star] using (starP x).2.2
    · simpa [star] using (starP x).2.2.symm
    · exact (ne rfl).elim
  let crossCol : (Fin 3 ⊕ Fin 2) × Fin 8 → Cls :=
    fun e => Sum.elim (fun j => col (j, e.2)) (fun b => star b e.2) e.1
  have crossMiss (e : (Fin 3 ⊕ Fin 2) × Fin 8) (he : isCross own e) : e.2 ∉ pts (crossCol e) := by
    rcases e with ⟨j | b, x⟩
    · exact (colL j x he).1
    · exact starMiss b x
  refine ⟨fun i => if i ∈ F0 then 0 else code (cls i), fun e => code (crossCol e),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hn
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hn
    simp only [notF0 i a ha, ↓reduceIte]
    exact codeNZ _
  · intro i j ne meet
    by_cases hi : i ∈ F0 <;> by_cases hj : j ∈ F0
    · exact (meet (f0disj i hi j hj ne)).elim
    · simp only [hi, hj, ↓reduceIte]; exact (codeNZ _).symm
    · simp only [hi, hj, ↓reduceIte]; exact codeNZ _
    · simp only [hi, hj, ↓reduceIte]
      intro e
      exact meet (sameDisj i j hi hj ne (codeInj e))
  · intro i j a ne ha hb
    simp only [notF0 i a ha, notF0 j a hb, ↓reduceIte]
    exact fun e => sameRain i j a ne ha hb (codeInj e)
  · intro e; exact codeNZ _
  · intro e he i hx
    by_cases hi : i ∈ F0
    · simp only [hi, ↓reduceIte]; exact codeNZ _
    · simp only [hi, ↓reduceIte]
      intro c
      exact crossMiss e he (codeInj c ▸ inPts i hi hx)
  · intro j x hx i hi
    simp only [notF0 i j hi, ↓reduceIte]
    intro c
    have mem : cls i ∈ tri j := by
      rw [htri]; exact mem_image_of_mem cls (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have eq : col (j,x) = cls i := codeInj c
    exact (colL j x hx).2 (eq.symm ▸ mem)
  · rintro ⟨a | b, x⟩ ⟨a' | b', y⟩ he hd ne touch c
    · have ceq : col (a, x) = col (a', y) := codeInj c
      simp only [isCross, Sum.elim_inl] at he hd
      simp only [Sum.inl.injEq] at touch
      rcases touch with t | t
      · subst t
        exact colA a x y he hd (fun h => ne (by rw [h])) ceq
      · subst t
        exact colP a a' x he hd (fun h => ne (by rw [h])) ceq
    · have ceq : col (a, x) = star b' y := codeInj c
      simp only [isCross, Sum.elim_inl] at he
      have t : x = y := by simpa using touch
      subst t
      exact starCol b' a x he ceq.symm
    · have ceq : star b x = col (a', y) := codeInj c
      simp only [isCross, Sum.elim_inl] at hd
      have t : x = y := by simpa using touch
      subst t
      exact starCol b a' x hd ceq
    · have ceq : star b x = star b' y := codeInj c
      simp only [Sum.inr.injEq] at touch
      rcases touch with t | t
      · subst t
        exact (fun h => ne (by rw [h])) (starInj b ceq)
      · subst t
        exact starDiff b b' (fun h => ne (by rw [h])) x ceq

theorem canonical_colours (own : Fin 28 → Option (Fin 3))
    (free : ∀ i ∈ F0, own i = none)
    (disj : ∀ i j a, i ≠ j → own i = some a → own j = some a → Disjoint (ends i) (ends j))
    (heavy : ∀ a, 2 ≤ (univ.filter (fun i => own i = some a)).card)
    (total : 8 ≤ ∑ a, (univ.filter (fun i => own i = some a)).card) :
    ∃ (f : Fin 28 → Fin 13) (h : (Fin 3 ⊕ Fin 2) × Fin 8 → Fin 13),
      (∀ i ∈ F0, f i = 0) ∧
      (∀ i, own i ≠ none → f i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ Disjoint (ends i) (ends j) → f i ≠ f j) ∧
      (∀ i j a, i ≠ j → own i = some a → own j = some a → f i ≠ f j) ∧
      (∀ e, h e ≠ 0) ∧
      (∀ e, isCross own e → ∀ i, e.2 ∈ ends i → h e ≠ f i) ∧
      (∀ j x, x ∉ cov own j → ∀ i, own i = some j → h (Sum.inl j, x) ≠ f i) ∧
      (∀ e d, isCross own e → isCross own d → e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → h e ≠ h d) := by
  exact canonical_all own free disj (fun j => (by decide : 1 ≤ 2).trans (heavy j)) total

end EFLK8Canon
