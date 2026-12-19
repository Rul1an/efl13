module
public import EFL13.BoundedSterren
public import EFL13.BoundedSlot
@[expose] public section

/-!
# De universele lijn

Snijdt een lijn `L` van een lineaire familie alle andere lijnen, dan is de familie met `k` kleuren te kleuren zodra
`k ≥ Δ`, `k ≥ |L|·(r-1) + 1` en `m ≤ 2k` (`universele_lijn`). `L` krijgt een eigen kleur; de andere lijnen zijn
stralen, ingedeeld naar hun snijpunt met `L`, en worden met `sterinductie` gekleurd uit `k - 1` kleuren.
-/

namespace UniverseelLean

open Finset

variable {V : Type*} [DecidableEq V]

/-- Een straal snijdt de universele lijn in precies één punt. -/
theorem inter_eq_singleton {F : Finset (Finset V)} {L : Finset V}
    (hL : TutteLean.Universeel F L) (lin : EFLResearch.LinearOn F) {x : Finset V}
    (hx : x ∈ F.erase L) : ∃ p, p ∈ L ∧ p ∈ x ∧ L ∩ x = {p} := by
  obtain ⟨hLF, huniv⟩ := hL
  obtain ⟨hxL, hxF⟩ := mem_erase.1 hx
  obtain ⟨p, hpL, hpx⟩ := not_disjoint_iff.1 (huniv x hxF hxL)
  refine ⟨p, hpL, hpx, ?_⟩
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_inter.2 ⟨hpL, hpx⟩, ?_⟩
  intro z hz
  obtain ⟨hzL, hzx⟩ := mem_inter.1 hz
  exact lin L hLF x hxF (Ne.symm hxL) hzL hzx hpL hpx

/-- **De universele lijn.** -/
theorem universele_lijn (F : Finset (Finset V)) (r k : ℕ) {L : Finset V}
    (hL : TutteLean.Universeel F L) (lin : EFLResearch.LinearOn F)
    (rank : ∀ a ∈ F, a.card ≤ r) (hdeg : ∀ x, EFLResearch.deg F x ≤ k)
    (hk : L.card * (r - 1) + 1 ≤ k) (hm : F.card ≤ 2 * k) :
    ∃ c : Finset V → ℕ, (∀ a ∈ F, c a < k) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have hLF : L ∈ F := hL.1
  have hpt := fun x hx => inter_eq_singleton hL lin (x := x) hx
  -- de vier tellingen voor de sterinductie
  have hster : ∀ x ∈ F.erase L, (fun x => L ∩ x) x ∈ (F.erase L).image (fun x => L ∩ x) :=
    fun x hx => mem_image_of_mem _ hx
  have hS : ∀ p ∈ (F.erase L).image (fun x => L ∩ x), ∃ q, q ∈ L ∧ p = {q} := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨q, hqL, -, hq⟩ := hpt x hx
    exact ⟨q, hqL, hq⟩
  have H5 : ((F.erase L).image (fun x => L ∩ x)).card * (r - 1) ≤ k - 1 := by
    have hsub : (F.erase L).image (fun x => L ∩ x) ⊆ L.image (fun q => ({q} : Finset V)) := by
      intro p hp
      obtain ⟨q, hqL, rfl⟩ := hS p hp
      exact mem_image_of_mem _ hqL
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := Nat.mul_le_mul_right (r - 1) h1
    omega
  have H4 : (F.erase L).card ≤ 2 * (k - 1) + 1 := by
    rw [card_erase_of_mem hLF]
    omega
  have H1 : ∀ p ∈ (F.erase L).image (fun x => L ∩ x), ∀ T ⊆ F.erase L,
      (∀ x ∈ T, (fun x => L ∩ x) x = p) → T.card ≤ k - 1 := by
    intro p hp T hT hTp
    obtain ⟨q, hqL, rfl⟩ := hS p hp
    have hsub : insert L T ⊆ F.filter (q ∈ ·) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hxT
      · exact mem_filter.2 ⟨hLF, hqL⟩
      · have hq : q ∈ L ∩ x := by
          have e : L ∩ x = {q} := hTp x hxT
          rw [e]
          exact mem_singleton_self q
        exact mem_filter.2 ⟨(mem_erase.1 (hT hxT)).2, (mem_inter.1 hq).2⟩
    have hLT : L ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hLT] at h1
    have h2 := hdeg q
    unfold EFLResearch.deg at h2
    omega
  have G : ∀ y ∈ F.erase L, ∀ p ∈ (F.erase L).image (fun x => L ∩ x), p ≠ (fun x => L ∩ x) y →
      ∀ T ⊆ F.erase L, (∀ x ∈ T, (fun x => L ∩ x) x = p ∧ ¬ Disjoint y x) → T.card ≤ r - 1 := by
    intro y hy p hp hpy T hT hTp
    obtain ⟨py, hpyL, hpyy, hy1⟩ := hpt y hy
    obtain ⟨q, hqL, rfl⟩ := hS p hp
    have hqne : q ≠ py := by
      intro e
      apply hpy
      rw [e]
      exact hy1.symm
    have hyF : y ∈ F := (mem_erase.1 hy).2
    have hqx : ∀ x ∈ T, q ∈ x := by
      intro x hx
      have e : L ∩ x = {q} := (hTp x hx).1
      have hq : q ∈ L ∩ x := by
        rw [e]
        exact mem_singleton_self q
      exact (mem_inter.1 hq).2
    have hw : ∀ x ∈ T, ∃ z, z ∈ y ∧ z ∈ x := fun x hx => not_disjoint_iff.1 (hTp x hx).2
    have hcard : T.card ≤ (y.erase py).card := by
      apply card_le_card_of_injOn (fun x => if h : ∃ z, z ∈ y ∧ z ∈ x then h.choose else py)
      · intro x hx
        have h := hw x hx
        simp only [dite_eq_left h]
        refine mem_erase.2 ⟨?_, h.choose_spec.1⟩
        intro e
        have hpx : py ∈ L ∩ x := mem_inter.2 ⟨hpyL, e ▸ h.choose_spec.2⟩
        have e2 : L ∩ x = {q} := (hTp x hx).1
        rw [e2] at hpx
        exact hqne (mem_singleton.1 hpx).symm
      · intro x hx x' hx' e
        have h := hw x hx
        have h' := hw x' hx'
        simp only [dite_eq_left h, dite_eq_left h'] at e
        by_contra hne
        have hzq := lin x (mem_erase.1 (hT hx)).2 x' (mem_erase.1 (hT hx')).2 hne
          h.choose_spec.2 (e ▸ h'.choose_spec.2) (hqx x hx) (hqx x' hx')
        have hqy : q ∈ L ∩ y := mem_inter.2 ⟨hqL, hzq ▸ h.choose_spec.1⟩
        rw [hy1] at hqy
        exact hqne (mem_singleton.1 hqy)
    rw [card_erase_of_mem hpyy] at hcard
    have h3 := rank y hyF
    omega
  obtain ⟨g, hgK, hgp⟩ := sterinductie ((F.erase L).image (fun x => L ∩ x)) (F.erase L)
    (fun x => L ∩ x) (fun x y => ¬ Disjoint x y) (k - 1) (r - 1) hster
    (fun x y h hd => h hd.symm) G H1 H4 H5
  refine ⟨fun x => if x = L then k - 1 else g x, ?_, ?_⟩
  · intro a ha
    by_cases haL : a = L
    · simp only [ite_eq_left haL]
      omega
    · simp only [ite_eq_right haL]
      have h := hgK a (mem_erase.2 ⟨haL, ha⟩)
      omega
  · intro a ha b hb hab hne
    by_cases haL : a = L <;> by_cases hbL : b = L
    · exact absurd (haL.trans hbL.symm) hab
    · simp only [ite_eq_left haL, ite_eq_right hbL]
      have h := hgK b (mem_erase.2 ⟨hbL, hb⟩)
      omega
    · simp only [ite_eq_right haL, ite_eq_left hbL]
      have h := hgK a (mem_erase.2 ⟨haL, ha⟩)
      omega
    · simp only [ite_eq_right haL, ite_eq_right hbL]
      exact hgp a (mem_erase.2 ⟨haL, ha⟩) b (mem_erase.2 ⟨hbL, hb⟩) hab
        (not_disjoint_iff_nonempty_inter.2 hne)

end UniverseelLean

