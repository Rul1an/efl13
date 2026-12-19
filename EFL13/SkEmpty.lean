module
public import EFL13.SkFrame
public import EFL13.F3NormalForm
@[expose] public section

/-! Empty skeleton types (Claude, `TABEL.md`, "leeg"): two fives carry at most five quads and
three fives at most three. -/
namespace EFLSK
open Finset EFLF3

/-- Two different candidates meeting in at most one point. -/
def Compat (a b : ℕ) : Prop := (maskSet a ∩ maskSet b).card ≤ 1 ∧ a ≠ b

instance (a b : ℕ) : Decidable (Compat a b) := by unfold Compat; infer_instance

theorem no_four_cand : ∀ m1 ∈ nfCand, ∀ m2 ∈ nfCand, Compat m1 m2 → ∀ m3 ∈ nfCand, Compat m1 m3 →
    Compat m2 m3 → ∀ m4 ∈ nfCand, Compat m1 m4 → Compat m2 m4 → Compat m3 m4 → False := by
  decide +kernel

/-- Two fives carry at most five quads. -/
theorem two_fives_six_quads_impossible {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2) (quads : 6 ≤ (Q.filter (fun L => L.card = 4)).card) :
    False := by
  obtain ⟨e, h5, hk1, hk2⟩ := normal_form_meet linear fives (by omega) (Or.inl (by omega))
  set P := (Q.filter (fun L => L.card = 4)).image (·.image e)
  have cP : 6 ≤ P.card := by rw [card_image_of_injective _ (image_injective e.injective)]; exact quads
  have k21 : K2 ∈ P.erase K1 := mem_erase.mpr ⟨by decide, hk2⟩
  obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (show 4 ≤ ((P.erase K1).erase K2).card by
    rw [card_erase_of_mem k21, card_erase_of_mem hk1]; omega)
  obtain ⟨X, hX⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨Y, W, V, nYW, nYV, nWV, hR⟩ := card_eq_three.mp (show (t.erase X).card = 3 by
    rw [card_erase_of_mem hX, ct])
  have inT : ∀ Z ∈ ({Y, W, V} : Fam), Z ∈ t ∧ Z ≠ X := fun Z hZ => by
    have := mem_erase.mp (hR ▸ hZ)
    exact ⟨this.2, this.1⟩
  have mem : ∀ Z ∈ t, Z ∈ P ∧ Z ≠ K1 ∧ Z ≠ K2 := fun Z hZ => by
    have := mem_erase.mp (ht hZ)
    exact ⟨mem_of_mem_erase this.2, (mem_erase.mp this.2).1, this.1⟩
  have cand := fun Z (hZ : Z ∈ t) => frame_cand linear h5 hk1 hk2 (mem Z hZ).1 (mem Z hZ).2.1 (mem Z hZ).2.2
  have lin := fun Z (hZ : Z ∈ t) Z' (hZ' : Z' ∈ t) (ne : Z ≠ Z') =>
    image_linear (e := e) linear Z (image_mem (p := fun n => n = 4) (mem Z hZ).1).1 Z'
      (image_mem (p := fun n => n = 4) (mem Z' hZ').1).1 ne
  obtain ⟨y, hyt⟩ := inT Y (by simp)
  obtain ⟨w, hwt⟩ := inT W (by simp)
  obtain ⟨v, hvt⟩ := inT V (by simp)
  obtain ⟨m1, h1, e1⟩ := cand X hX
  obtain ⟨m2, h2, e2⟩ := cand Y y
  obtain ⟨m3, h3, e3⟩ := cand W w
  obtain ⟨m4, h4, e4⟩ := cand V v
  have dist : ∀ {a b : ℕ} {A B : Finset (Fin 13)}, maskSet a = A → maskSet b = B → A ≠ B → a ≠ b :=
    fun ea eb ne h => ne (ea ▸ eb ▸ h ▸ rfl)
  subst e1 e2 e3 e4
  exact no_four_cand m1 h1 m2 h2 ⟨lin _ hX _ y hyt.symm, dist rfl rfl hyt.symm⟩
    m3 h3 ⟨lin _ hX _ w hwt.symm, dist rfl rfl hwt.symm⟩ ⟨lin _ y _ w nYW, dist rfl rfl nYW⟩
    m4 h4 ⟨lin _ hX _ v hvt.symm, dist rfl rfl hvt.symm⟩ ⟨lin _ y _ v nYV, dist rfl rfl nYV⟩
    ⟨lin _ w _ v nWV, dist rfl rfl nWV⟩

/-- Three fives carry at most three quads: every quad passes through the outer point and a
private point of the first five, and that five has three private points. -/
theorem three_fives_four_quads_impossible {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (fives : (Q.filter (fun L => L.card = 5)).card = 3) (quads : 4 ≤ (Q.filter (fun L => L.card = 4)).card) :
    False := by
  obtain ⟨A, B, C, nAB, nAC, nBC, hF⟩ := card_eq_three.mp fives
  have fiveMem : ∀ X ∈ ({A, B, C} : Fam), X ∈ Q ∧ X.card = 5 := fun X hx => mem_filter.mp (hF ▸ hx)
  obtain ⟨qA, cA⟩ := fiveMem A (by simp)
  obtain ⟨qB, cB⟩ := fiveMem B (by simp)
  obtain ⟨qC, cC⟩ := fiveMem C (by simp)
  set P := Q.filter (fun L => L.card = 4)
  have meet : ∀ K ∈ P, (K ∩ A).card ≤ 1 ∧ (K ∩ B).card ≤ 1 ∧ (K ∩ C).card ≤ 1 := by
    intro K hK
    obtain ⟨kq, kc⟩ := mem_filter.mp hK
    have ne : ∀ X : Finset (Fin 13), X.card = 5 → K ≠ X := fun X h e => by rw [e] at kc; omega
    exact ⟨linear _ kq _ qA (ne A cA), linear _ kq _ qB (ne B cB), linear _ kq _ qC (ne C cC)⟩
  obtain ⟨K0, hK0⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A ∪ B ∪ C := by
    by_contra! h
    obtain ⟨m1, m2, m3⟩ := meet K0 hK0
    have sub : K0 ⊆ (K0 ∩ A) ∪ (K0 ∩ B) ∪ (K0 ∩ C) := by
      intro x hx
      have := h x
      simp only [mem_union, mem_inter] at this ⊢
      tauto
    have := card_union_le ((K0 ∩ A) ∪ (K0 ∩ B)) (K0 ∩ C)
    have := card_union_le (K0 ∩ A) (K0 ∩ B)
    have := card_le_card sub
    have := (mem_filter.mp hK0).2
    omega
  obtain ⟨tAB, tAC, _, cU, none⟩ :=
    triangle cA cB cC (linear A qA B qB nAB) (linear A qA C qC nAC) (linear B qB C qC nBC) hz
  have out : ∀ x, x ∉ A ∪ B ∪ C → x = z := by
    intro x hx
    by_contra ne
    have := card_le_card (show A ∪ B ∪ C ⊆ (univ.erase z).erase x from fun y hy =>
      mem_erase.mpr ⟨fun e => hx (e ▸ hy), mem_erase.mpr ⟨fun e => hz (e ▸ hy), mem_univ y⟩⟩)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne, mem_univ x⟩), card_erase_of_mem (mem_univ z),
      card_univ, Fintype.card_fin] at this
    omega
  have priv : (A \ (B ∪ C)).card = 3 := by
    have := card_sdiff_add_card_inter A (B ∪ C)
    rw [inter_union_distrib_left] at this
    have := card_union_add_card_inter (A ∩ B) (A ∩ C)
    have empty : (A ∩ B) ∩ (A ∩ C) = ∅ := by
      ext x
      simp only [mem_inter, notMem_empty, iff_false]
      exact fun h => none x h.1.1 h.1.2 h.2.2
    rw [empty, card_empty] at this
    omega
  have shape := fun K (hK : K ∈ P) => quad_shape (mem_filter.mp hK).2 (meet K hK).1 (meet K hK).2.1
    (meet K hK).2.2 out
  have sub : P.image (fun K => K ∩ A) ⊆ (A \ (B ∪ C)).powersetCard 1 := by
    intro X hX
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hX
    obtain ⟨p, hp⟩ := card_eq_one.mp (shape K hK).2.1
    obtain ⟨r, hr⟩ := card_eq_one.mp (shape K hK).2.2.1
    obtain ⟨s, hs⟩ := card_eq_one.mp (shape K hK).2.2.2
    obtain ⟨pB, pC, _⟩ := quad_private (mem_filter.mp hK).2 out hp hr hs
    refine mem_powersetCard.mpr ⟨?_, (shape K hK).2.1⟩
    rw [hp, singleton_subset_iff, mem_sdiff, mem_union]
    exact ⟨(mem_inter.mp (hp ▸ mem_singleton_self p)).2, fun h => h.elim pB pC⟩
  have inj : Set.InjOn (fun K => K ∩ A) P := by
    intro K hK K' hK' eq
    simp only at eq
    by_contra ne
    obtain ⟨p, hp⟩ := card_eq_one.mp (shape K hK).2.1
    have pK := mem_inter.mp (hp ▸ mem_singleton_self p)
    have pK' : p ∈ K' := (mem_inter.mp ((show K' ∩ A = {p} from eq ▸ hp) ▸ mem_singleton_self p)).1
    have pz : p ≠ z := fun h => hz (by simp [← h, pK.2])
    have := two_le_inter pz pK.1 (shape K hK).1 pK' (shape K' hK').1
    have := linear K (mem_filter.mp hK).1 K' (mem_filter.mp hK').1 ne
    omega
  have := card_le_card sub
  rw [card_image_of_injOn inj, card_powersetCard, priv] at this
  have c31 : Nat.choose 3 1 = 3 := rfl
  omega

end EFLSK

