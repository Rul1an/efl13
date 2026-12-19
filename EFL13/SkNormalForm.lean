module
public import EFL13.SkNormal
public import EFL13.SkLookup
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

/-! Normal form (LEMMA.md, section 3): after a permutation of the points the two fives are
`F1 = {0,1,2,3,4}`, `F2 = {0,5,6,7,8}` and two of the quads are `K1 = {1,5,9,10}`, `K2 = {2,6,9,11}`. -/
namespace EFLSK
open Finset EFLF3

/-- Standard point `s` is sent to the matching actual point. -/
def label (a0 a1 a2 a3 a4 b1 b2 b3 b4 o0 o1 o2 o3 : Fin 13) : Fin 13 → Fin 13 :=
  ![a0, a1, a2, a3, a4, b1, b2, b3, b4, o0, o1, o2, o3]

theorem pts_F1 : ∀ s, s ∈ F1 → s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by decide
theorem pts_F2 : ∀ s, s ∈ F2 → s = 0 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by decide
theorem pts_K1 : ∀ s, s ∈ K1 → s = 1 ∨ s = 5 ∨ s = 9 ∨ s = 10 := by decide
theorem pts_K2 : ∀ s, s ∈ K2 → s = 2 ∨ s = 6 ∨ s = 9 ∨ s = 11 := by decide
theorem base_cards : F1.card = 5 ∧ F2.card = 5 ∧ K1.card = 4 ∧ K2.card = 4 := by decide

/-- Three distinct points removed from a set leave the rest. -/
theorem erase3 {X : Finset (Fin 13)} {u v w : Fin 13} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : (((X.erase u).erase v).erase w).card + 3 = X.card := by
  have h1 : v ∈ X.erase u := mem_erase.mpr ⟨uv.symm, hv⟩
  have h2 : w ∈ (X.erase u).erase v := mem_erase.mpr ⟨vw.symm, mem_erase.mpr ⟨uw.symm, hw⟩⟩
  have := card_erase_add_one h2
  have := card_erase_add_one h1
  have := card_erase_add_one hu
  omega

theorem of_erase3 {X : Finset (Fin 13)} {u v w x : Fin 13}
    (h : x ∈ ((X.erase u).erase v).erase w) : x ∈ X :=
  mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))

theorem to_erase3 {X : Finset (Fin 13)} {u v w x : Fin 13} (hx : x ∈ X) (xu : x ≠ u) (xv : x ≠ v)
    (xw : x ≠ w) : x ∈ ((X.erase u).erase v).erase w :=
  mem_erase.mpr ⟨xw, mem_erase.mpr ⟨xv, mem_erase.mpr ⟨xu, hx⟩⟩⟩

/-- Normal form for two fives and at least three quads, when the fives meet (automatic for
four or more quads). -/
theorem normal_form_meet {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2) (quads : 3 ≤ (Q.filter (fun L => L.card = 4)).card)
    (meet : 4 ≤ (Q.filter (fun L => L.card = 4)).card ∨
      ∀ A ∈ Q, ∀ B ∈ Q, A.card = 5 → B.card = 5 → A ≠ B → (A ∩ B).Nonempty) :
    ∃ e : Fin 13 ≃ Fin 13, (Q.filter (fun L => L.card = 5)).image (·.image e) = {F1, F2} ∧
      K1 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e) ∧
      K2 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e) := by
  obtain ⟨A, B, nAB, hF⟩ := card_eq_two.mp fives
  have fiveMem : ∀ X ∈ ({A, B} : Fam), X ∈ Q ∧ X.card = 5 := fun X hx => mem_filter.mp (hF ▸ hx)
  obtain ⟨qA, cA⟩ := fiveMem A (by simp)
  obtain ⟨qB, cB⟩ := fiveMem B (by simp)
  set P := Q.filter (fun L => L.card = 4)
  have shape : ∀ K ∈ P, K.card = 4 ∧ (K ∩ A).card ≤ 1 ∧ (K ∩ B).card ≤ 1 := by
    intro K hK
    obtain ⟨kq, kc⟩ := mem_filter.mp hK
    have ne : ∀ X : Finset (Fin 13), X.card = 5 → K ≠ X := fun X h e => by rw [e] at kc; omega
    exact ⟨kc, linear _ kq _ qA (ne A cA), linear _ kq _ qB (ne B cB)⟩
  have lin : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → (K ∩ K').card ≤ 1 := fun K hK K' hK' ne =>
    linear K (mem_filter.mp hK).1 K' (mem_filter.mp hK').1 ne
  have one : (A ∩ B).card = 1 := by
    have := card_pos.mpr (meet.elim (fives_meet lin shape cA cB) (fun h => h A qA B qB cA cB nAB))
    have := linear A qA B qB nAB
    omega
  obtain ⟨a0, ha0⟩ := card_eq_one.mp one
  have a0AB := mem_inter.mp (ha0 ▸ mem_singleton_self a0)
  obtain ⟨K, hK, K', hK', nK, k2, k2', ⟨o0, ho0⟩⟩ := adjacent_quads lin shape cA cB one quads
  obtain ⟨o0K, o0K'⟩ := mem_inter.mp ho0
  have o0AB := (mem_sdiff.mp o0K).2
  have o0A : o0 ∉ A := fun h => o0AB (mem_union_left _ h)
  have o0B : o0 ∉ B := fun h => o0AB (mem_union_right _ h)
  obtain ⟨a1, b1, o1, a1A, a1B, b1B, b1A, o1A, o1B, o10, rfl⟩ :=
    quad_points (shape K hK).1 (shape K hK).2.1 (shape K hK).2.2 k2 o0K
  obtain ⟨a2, b2, o2, a2A, a2B, b2B, b2A, o2A, o2B, o20, rfl⟩ :=
    quad_points (shape K' hK').1 (shape K' hK').2.1 (shape K' hK').2.2 k2' o0K'
  have common : ∀ u, u ∈ ({a1, b1, o0, o1} : Finset (Fin 13)) → u ∈ ({a2, b2, o0, o2} : Finset (Fin 13)) →
      u ≠ o0 → False := fun u h h' ne => by
    have := two_le_inter ne h (by simp) h' (by simp)
    have := lin _ hK _ hK' nK
    omega
  have a12 : a1 ≠ a2 := fun e => common a1 (by simp) (by simp [e]) (fun h => o0A (h ▸ a1A))
  have b12 : b1 ≠ b2 := fun e => common b1 (by simp) (by simp [e]) (fun h => o0B (h ▸ b1B))
  have o12 : o1 ≠ o2 := fun e => common o1 (by simp) (by simp [e]) o10
  have ne_of : ∀ {u v : Fin 13} {X : Finset (Fin 13)}, u ∈ X → v ∉ X → u ≠ v := fun hu hv e => hv (e ▸ hu)
  obtain ⟨a3, a4, _, hA⟩ := card_eq_two.mp (show (((A.erase a0).erase a1).erase a2).card = 2 by
    have := erase3 a0AB.1 a1A a2A (ne_of a0AB.2 a1B) (ne_of a0AB.2 a2B) a12; omega)
  obtain ⟨b3, b4, _, hB⟩ := card_eq_two.mp (show (((B.erase a0).erase b1).erase b2).card = 2 by
    have := erase3 a0AB.2 b1B b2B (ne_of a0AB.1 b1A) (ne_of a0AB.1 b2A) b12; omega)
  have cO : ((A ∪ B)ᶜ).card = 4 := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter A B
    omega
  have inO : ∀ {u : Fin 13}, u ∉ A → u ∉ B → u ∈ (A ∪ B)ᶜ := fun hA hB =>
    mem_compl.mpr (fun h => (mem_union.mp h).elim hA hB)
  obtain ⟨o3, hO⟩ := card_eq_one.mp (show ((((A ∪ B)ᶜ.erase o0).erase o1).erase o2).card = 1 by
    have := erase3 (inO o0A o0B) (inO o1A o1B) (inO o2A o2B) o10.symm o20.symm o12; omega)
  let g := label a0 a1 a2 a3 a4 b1 b2 b3 b4 o0 o1 o2 o3
  have surj : Function.Surjective g := by
    intro x
    by_cases xA : x ∈ A
    · by_cases x0 : x = a0
      · exact ⟨0, x0.symm⟩
      by_cases x1 : x = a1
      · exact ⟨1, x1.symm⟩
      by_cases x2 : x = a2
      · exact ⟨2, x2.symm⟩
      rcases mem_insert.mp (hA ▸ to_erase3 xA x0 x1 x2) with h | h
      · exact ⟨3, h.symm⟩
      · exact ⟨4, (mem_singleton.mp h).symm⟩
    by_cases xB : x ∈ B
    · by_cases x0 : x = a0
      · exact ⟨0, x0.symm⟩
      by_cases x1 : x = b1
      · exact ⟨5, x1.symm⟩
      by_cases x2 : x = b2
      · exact ⟨6, x2.symm⟩
      rcases mem_insert.mp (hB ▸ to_erase3 xB x0 x1 x2) with h | h
      · exact ⟨7, h.symm⟩
      · exact ⟨8, (mem_singleton.mp h).symm⟩
    by_cases x0 : x = o0
    · exact ⟨9, x0.symm⟩
    by_cases x1 : x = o1
    · exact ⟨10, x1.symm⟩
    by_cases x2 : x = o2
    · exact ⟨11, x2.symm⟩
    exact ⟨12, (mem_singleton.mp (hO ▸ to_erase3 (inO xA xB) x0 x1 x2)).symm⟩
  have bij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have a34 : a3 ∈ A ∧ a4 ∈ A := ⟨of_erase3 (hA ▸ mem_insert_self a3 {a4}),
    of_erase3 (hA ▸ mem_insert_of_mem (mem_singleton_self a4))⟩
  have b34 : b3 ∈ B ∧ b4 ∈ B := ⟨of_erase3 (hB ▸ mem_insert_self b3 {b4}),
    of_erase3 (hB ▸ mem_insert_of_mem (mem_singleton_self b4))⟩
  obtain ⟨c1, c2, c3, c4⟩ := base_cards
  have eA := image_eq_of_labelling bij (T := F1) (X := A) (fun s hs => by
    rcases pts_F1 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [a0AB.1, a1A, a2A, a34.1, a34.2]) (by omega)
  have eB := image_eq_of_labelling bij (T := F2) (X := B) (fun s hs => by
    rcases pts_F2 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [a0AB.2, b1B, b2B, b34.1, b34.2]) (by omega)
  have eK := image_eq_of_labelling bij (T := K1) (X := {a1, b1, o0, o1}) (fun s hs => by
    rcases pts_K1 s hs with rfl | rfl | rfl | rfl <;> simp [g, label]) (by rw [c3]; exact card_le_four)
  have eK' := image_eq_of_labelling bij (T := K2) (X := {a2, b2, o0, o2}) (fun s hs => by
    rcases pts_K2 s hs with rfl | rfl | rfl | rfl <;> simp [g, label]) (by rw [c4]; exact card_le_four)
  refine ⟨(Equiv.ofBijective g bij).symm, ?_, mem_image.mpr ⟨_, hK, eK⟩, mem_image.mpr ⟨_, hK', eK'⟩⟩
  rw [hF, image_insert, image_singleton, eA, eB]

theorem normal_form_q4 {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2) (quads : (Q.filter (fun L => L.card = 4)).card = 4) :
    ∃ e : Fin 13 ≃ Fin 13, (Q.filter (fun L => L.card = 5)).image (·.image e) = {F1, F2} ∧
      K1 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e) ∧
      K2 ∈ (Q.filter (fun L => L.card = 4)).image (·.image e) :=
  normal_form_meet linear fives (by omega) (Or.inl (by omega))

end EFLSK

