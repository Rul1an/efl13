module
public import EFL13.BoundedKoppeling
@[expose] public section

/-!
# Sluitstukken rond het koppelingslemma

* De uitzondering is nodig: met een lijn die alle andere snijdt en `|F| = 2k` bestaat de verdeling in paren niet.
* De n-kleuring op n punten, met het geval van een universele lijn als zichtbare hypothese `huniv`. Dat geval is
  elders opgelost (`outputs/bounded-rank-schedule`) en wordt hier niet herhaald.
* Een concreet voorbeeld waarop alle hypothesen van het koppelingslemma gelden.
-/

namespace TutteLean

variable {V : Type*} [DecidableEq V]

/-- Een lijn van `F` die alle andere lijnen van `F` snijdt. -/
def Universeel (F : Finset (Finset V)) (a : Finset V) : Prop :=
  a ∈ F ∧ ∀ b ∈ F, b ≠ a → ¬ Disjoint a b

/-- Met een universele lijn passen in `k` klassen van hoogstens twee disjuncte lijnen hoogstens `2k - 1` lijnen. -/
theorem card_lt_of_universeel (F : Finset (Finset V)) (k : ℕ) {a : Finset V}
    (ha : Universeel F a) (c : Finset V → ℕ) (h1 : ∀ b ∈ F, c b < k)
    (h2 : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → c a = c b → Disjoint a b)
    (h3 : ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e) :
    F.card + 1 ≤ 2 * k := by
  classical
  obtain ⟨haF, huniv⟩ := ha
  have hmaps : ∀ b ∈ F.erase a, c b ∈ (Finset.range k).erase (c a) := by
    intro b hb
    obtain ⟨hba, hbF⟩ := Finset.mem_erase.1 hb
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (h1 b hbF)⟩
    intro heq
    exact huniv b hbF hba (h2 a haF b hbF (Ne.symm hba) heq.symm)
  have hfib : ∀ n ∈ (Finset.range k).erase (c a),
      ((F.erase a).filter fun b => c b = n).card ≤ 2 := by
    intro n _
    by_contra hgt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (Nat.lt_of_not_le hgt)
    obtain ⟨mx, cx⟩ := Finset.mem_filter.1 hx
    obtain ⟨my, cy⟩ := Finset.mem_filter.1 hy
    obtain ⟨mz, cz⟩ := Finset.mem_filter.1 hz
    rcases h3 x (Finset.mem_of_mem_erase mx) y (Finset.mem_of_mem_erase my) z
      (Finset.mem_of_mem_erase mz) (cx.trans cy.symm) (cx.trans cz.symm) with h | h | h
    · exact hxy h
    · exact hxz h
    · exact hyz h
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [Finset.card_erase_of_mem haF, Finset.card_erase_of_mem (Finset.mem_range.2 (h1 a haF)),
    Finset.card_range] at h
  have hpos : 0 < F.card := Finset.card_pos.2 ⟨a, haF⟩
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (h1 a haF)
  omega

/-- **De uitzondering is scherp.** Bij `|F| = 2k` bestaat de verdeling in paren precies dan als geen lijn alle
andere snijdt. -/
theorem koppeling_iff (F : Finset (Finset V)) (r k : ℕ) (hr : 4 ≤ r)
    (lin : EFLResearch.LinearOn F) (rank : ∀ a ∈ F, a.card ≤ r)
    (hdeg : ∀ x, EFLResearch.deg F x ≤ k) (hQ : r * (r - 1) + 1 ≤ k) (hm : F.card = 2 * k) :
    (∃ c : Finset V → ℕ, (∀ a ∈ F, c a < k) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → c a = c b → Disjoint a b) ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e) ↔
      ¬ ∃ a, Universeel F a := by
  constructor
  · rintro ⟨c, h1, h2, h3⟩ ⟨a, ha⟩
    have h := card_lt_of_universeel F k ha c h1 h2 h3
    omega
  · intro h
    refine koppelingslemma F r k hr lin rank hdeg hQ (by omega) (fun _ a ha => ?_)
    by_contra hno
    exact h ⟨a, ha, fun b hb hne hd => hno ⟨b, hb, hne, hd⟩⟩

/-- Lineariteit in de vorm "twee lijnen delen hoogstens één punt". -/
theorem linearOn_of_card_inter_le (F : Finset (Finset V))
    (h : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) : EFLResearch.LinearOn F := by
  intro a ha b hb hab x y hxa hxb hya hyb
  exact Finset.card_le_one.1 (h a ha b hb hab) x (Finset.mem_inter.2 ⟨hxa, hxb⟩) y
    (Finset.mem_inter.2 ⟨hya, hyb⟩)

/-- In een lineaire familie van lijnen met minstens twee punten gaan door elk punt minder lijnen dan er punten
zijn. -/
theorem deg_lt_card [Fintype V] (F : Finset (Finset V)) (lin : EFLResearch.LinearOn F)
    (two : ∀ a ∈ F, 2 ≤ a.card) (x : V) : EFLResearch.deg F x + 1 ≤ Fintype.card V := by
  classical
  unfold EFLResearch.deg
  let f : Finset V → V := fun b => if h : (b.erase x).Nonempty then h.choose else x
  have hf : ∀ b ∈ F.filter (x ∈ ·), f b ∈ b ∧ f b ≠ x := by
    intro b hb
    obtain ⟨hbF, hxb⟩ := Finset.mem_filter.1 hb
    have h : (b.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxb]
      have h2 := two b hbF
      omega
    simp only [f, dite_eq_left h]
    have hmem := Finset.mem_erase.1 h.choose_spec
    exact ⟨hmem.2, hmem.1⟩
  have hle : (F.filter (x ∈ ·)).card ≤ ((Finset.univ : Finset V).erase x).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b hb
      exact Finset.mem_erase.2 ⟨(hf b hb).2, Finset.mem_univ _⟩
    · intro b hb b' hb' e
      by_contra hne
      have h1 := hf b hb
      have h2 := hf b' hb'
      have hxy := lin b (Finset.mem_filter.1 hb).1 b' (Finset.mem_filter.1 hb').1 hne
        (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb').2 h1.1 (e ▸ h2.1)
      exact h1.2 hxy.symm
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  omega

/-- **Sluitstuk naar de n-kleuring.** Een lineaire familie op `n` punten met lijnen van 2 tot `r` punten,
`r ≥ 4`, `n ≥ r(r-1) + 1` en hoogstens `2n` lijnen heeft een lijnkleuring met `n` kleuren, gegeven een oplossing
`huniv` voor het geval dat een lijn alle andere snijdt. -/
theorem kleuring_op_n_punten (n r : ℕ) (F : Finset (Finset (Fin n))) (hr : 4 ≤ r)
    (two : ∀ a ∈ F, 2 ≤ a.card) (rank : ∀ a ∈ F, a.card ≤ r)
    (lin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hQ : r * (r - 1) + 1 ≤ n) (hm : F.card ≤ 2 * n)
    (huniv : (∃ a, Universeel F a) → ∃ c : Finset (Fin n) → ℕ, (∀ a ∈ F, c a < n) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ c : Finset (Fin n) → ℕ, (∀ a ∈ F, c a < n) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have lin' := linearOn_of_card_inter_le F lin
  by_cases h : ∃ a, Universeel F a
  · exact huniv h
  · refine lijnkleuring F r n hr lin' rank (fun x => ?_) hQ hm (fun _ a ha => ?_)
    · have hd := deg_lt_card F lin' two x
      rw [Fintype.card_fin] at hd
      omega
    · by_contra hno
      exact h ⟨a, ha, fun b hb hne hd => hno ⟨b, hb, hne, hd⟩⟩

/-- De hypothesen van het koppelingslemma zijn samen vervulbaar: drie lijnen door een punt en een vierde lijn
daarbuiten, met `r = 4` en `k = 13`. -/
theorem voorbeeld : ∃ c : Finset ℕ → ℕ,
    (∀ a ∈ ({{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}, {10, 11, 12, 13}} : Finset (Finset ℕ)),
      c a < 13) ∧
    ∀ a ∈ ({{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}, {10, 11, 12, 13}} : Finset (Finset ℕ)),
    ∀ b ∈ ({{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}, {10, 11, 12, 13}} : Finset (Finset ℕ)),
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b :=
  lijnkleuring _ 4 13 (by norm_num) (linearOn_of_card_inter_le _ (by decide)) (by decide)
    (fun _ => (Finset.card_filter_le _ _).trans (by decide)) (by norm_num) (by decide)
    (fun h => absurd h (by decide))

end TutteLean

