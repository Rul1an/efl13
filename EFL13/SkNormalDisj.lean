module
public import EFL13.SkNormalForm
@[expose] public section

/-! Two disjoint fives and three quads: the three outer points carry exactly the three outer
pairs, one per quad, and a permutation brings the skeleton to `{0,1,2,3,4}, {5,6,7,8,9},
{0,5,10,11}, {1,6,10,12}, {2,7,11,12}` (Claude's representative, `skeletten.json`, type 2,3). -/
namespace EFLSK
open Finset EFLF3

def G2 : Finset (Fin 13) := maskSet 992
def H1 : Finset (Fin 13) := maskSet 3105
def H2 : Finset (Fin 13) := maskSet 5186
def H3 : Finset (Fin 13) := maskSet 6276

theorem disj_lines : G2 = {5, 6, 7, 8, 9} ∧ H1 = {0, 5, 10, 11} ∧ H2 = {1, 6, 10, 12} ∧
    H3 = {2, 7, 11, 12} := by decide

theorem pts_G2 : ∀ s, s ∈ G2 → s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by decide
theorem pts_H1 : ∀ s, s ∈ H1 → s = 0 ∨ s = 5 ∨ s = 10 ∨ s = 11 := by decide
theorem pts_H2 : ∀ s, s ∈ H2 → s = 1 ∨ s = 6 ∨ s = 10 ∨ s = 12 := by decide
theorem pts_H3 : ∀ s, s ∈ H3 → s = 2 ∨ s = 7 ∨ s = 11 ∨ s = 12 := by decide
theorem disj_cards : G2.card = 5 ∧ H1.card = 4 ∧ H2.card = 4 ∧ H3.card = 4 := by decide

theorem normal_form_disj3 {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2) (quads : (Q.filter (fun L => L.card = 4)).card = 3)
    (apart : ∃ A ∈ Q, ∃ B ∈ Q, A.card = 5 ∧ B.card = 5 ∧ A ≠ B ∧ ¬(A ∩ B).Nonempty) :
    ∃ e : Fin 13 ≃ Fin 13, (Q.filter (fun L => L.card = 5)).image (·.image e) = {F1, G2} ∧
      (Q.filter (fun L => L.card = 4)).image (·.image e) = {H1, H2, H3} := by
  obtain ⟨A, qA, B, qB, cA, cB, nAB, hAB⟩ := apart
  have hF : Q.filter (fun L => L.card = 5) = {A, B} := by
    obtain ⟨X, Y, _, hXY⟩ := card_eq_two.mp fives
    have mA : A ∈ ({X, Y} : Fam) := hXY ▸ mem_filter.mpr ⟨qA, cA⟩
    have mB : B ∈ ({X, Y} : Fam) := hXY ▸ mem_filter.mpr ⟨qB, cB⟩
    rw [hXY]
    simp only [mem_insert, mem_singleton] at mA mB
    rcases mA with rfl | rfl <;> rcases mB with rfl | rfl
    exacts [absurd rfl nAB, rfl, pair_comm _ _, absurd rfl nAB]
  set P := Q.filter (fun L => L.card = 4)
  have shape : ∀ K ∈ P, K.card = 4 ∧ (K ∩ A).card ≤ 1 ∧ (K ∩ B).card ≤ 1 := by
    intro K hK
    obtain ⟨kq, kc⟩ := mem_filter.mp hK
    have ne : ∀ X : Finset (Fin 13), X.card = 5 → K ≠ X := fun X h e => by rw [e] at kc; omega
    exact ⟨kc, linear _ kq _ qA (ne A cA), linear _ kq _ qB (ne B cB)⟩
  have lin : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → (K ∩ K').card ≤ 1 := fun K hK K' hK' ne =>
    linear K (mem_filter.mp hK).1 K' (mem_filter.mp hK').1 ne
  have h0 : (A ∩ B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hAB)
  have cO : ((A ∪ B)ᶜ).card = 3 := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter A B
    omega
  have exact2 : ∀ K ∈ P, (K \ (A ∪ B)).card = 2 := by
    intro K hK
    obtain ⟨K', hK', ne⟩ := exists_mem_ne (show 1 < P.card by omega) K
    have := card_union_add_card_inter (K \ (A ∪ B)) (K' \ (A ∪ B))
    have := card_le_card (union_subset (outer_sub A B K) (outer_sub A B K'))
    have := outer_two shape hK
    have := outer_two shape hK'
    have := outer_meet (A := A) (B := B) lin hK hK' ne.symm
    omega
  have pts := fun K (hK : K ∈ P) {o : Fin 13} (ho : o ∈ K \ (A ∪ B)) =>
    quad_points (shape K hK).1 (shape K hK).2.1 (shape K hK).2.2 (exact2 K hK) ho
  obtain ⟨K1', K2', K3', n12, n13, n23, hP⟩ := card_eq_three.mp quads
  have m1 : K1' ∈ P := by rw [hP]; simp
  have m2 : K2' ∈ P := by rw [hP]; simp
  have m3 : K3' ∈ P := by rw [hP]; simp
  have inO : ∀ {u : Fin 13}, u ∉ A → u ∉ B → u ∈ (A ∪ B)ᶜ := fun hA hB =>
    mem_compl.mpr (fun h => (mem_union.mp h).elim hA hB)
  have common : ∀ {K K'}, K ∈ P → K' ∈ P → K ≠ K' → ∀ u v, u ≠ v → u ∈ K → v ∈ K → u ∈ K' → v ∈ K' → False :=
    fun hK hK' ne u v uv uk vk uk' vk' => by
      have := two_le_inter uv uk vk uk' vk'
      have := lin _ hK _ hK' ne
      omega
  have meet12 : ((K1' \ (A ∪ B)) ∩ (K2' \ (A ∪ B))).Nonempty := by
    rw [← card_pos]
    have := card_union_add_card_inter (K1' \ (A ∪ B)) (K2' \ (A ∪ B))
    have := card_le_card (union_subset (outer_sub A B K1') (outer_sub A B K2'))
    have := exact2 _ m1
    have := exact2 _ m2
    omega
  obtain ⟨o1, ho1⟩ := meet12
  obtain ⟨o1K1, o1K2⟩ := mem_inter.mp ho1
  obtain ⟨a1, b1, o2, a1A, a1B, b1B, b1A, o2A, o2B, o21, e1⟩ := pts _ m1 o1K1
  obtain ⟨a2, b2, o3, a2A, a2B, b2B, b2A, o3A, o3B, o31, e2⟩ := pts _ m2 o1K2
  have o1A : o1 ∉ A := fun h => (mem_sdiff.mp o1K1).2 (mem_union_left _ h)
  have o1B : o1 ∉ B := fun h => (mem_sdiff.mp o1K1).2 (mem_union_right _ h)
  have o23 : o2 ≠ o3 := fun h => common m1 m2 n12 o1 o2 o21.symm (by simp [e1]) (by simp [e1])
    (by simp [e2]) (by simp [e2, h])
  obtain ⟨w, hw⟩ := card_eq_one.mp (show ((((A ∪ B)ᶜ).erase o1).erase o2).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨o21, inO o2A o2B⟩), card_erase_of_mem (inO o1A o1B), cO])
  have onlyO : ∀ x ∈ (A ∪ B)ᶜ, x = o1 ∨ x = o2 ∨ x = o3 := by
    have o3w : o3 = w := mem_singleton.mp (hw ▸ mem_erase.mpr ⟨o23.symm, mem_erase.mpr ⟨o31, inO o3A o3B⟩⟩)
    intro x hx
    by_cases x1 : x = o1
    · exact Or.inl x1
    by_cases x2 : x = o2
    · exact Or.inr (Or.inl x2)
    exact Or.inr (Or.inr ((mem_singleton.mp (hw ▸ mem_erase.mpr ⟨x2, mem_erase.mpr ⟨x1, hx⟩⟩)).trans o3w.symm))
  have o1K3 : o1 ∉ K3' := by
    intro h
    obtain ⟨_, _, o4, _, _, _, _, o4A, o4B, o41, e3⟩ := pts _ m3 (mem_sdiff.mpr ⟨h, fun h' =>
      (mem_union.mp h').elim o1A o1B⟩)
    rcases onlyO o4 (inO o4A o4B) with h4 | h4 | h4
    · exact o41 h4
    · exact common m1 m3 n13 o1 o2 o21.symm (by simp [e1]) (by simp [e1]) (by simp [e3])
        (by simp [e3, h4])
    · exact common m2 m3 n23 o1 o3 o31.symm (by simp [e2]) (by simp [e2]) (by simp [e3])
        (by simp [e3, h4])
  have o2K3 : o2 ∈ K3' \ (A ∪ B) := by
    by_contra h
    have sub : K3' \ (A ∪ B) ⊆ {o3} := by
      intro x hx
      rcases onlyO x (outer_sub A B K3' hx) with h' | h' | h'
      · exact absurd (h' ▸ (mem_sdiff.mp hx).1) o1K3
      · exact absurd (h' ▸ hx) h
      · exact h' ▸ mem_singleton_self _
    have := card_le_card sub
    rw [exact2 _ m3, card_singleton] at this
    omega
  obtain ⟨a3, b3, o3', a3A, a3B, b3B, b3A, o3A', o3B', o32, e3⟩ := pts _ m3 o2K3
  have o33 : o3' = o3 := by
    rcases onlyO o3' (inO o3A' o3B') with h | h | h
    · exact absurd (h ▸ (show o3' ∈ K3' by simp [e3])) o1K3
    · exact absurd h o32
    · exact h
  subst o33
  have dA : ∀ {u v : Fin 13} {X : Finset (Fin 13)} {K K' : Finset (Fin 13)}, K ∈ P → K' ∈ P → K ≠ K' →
      ∀ o, u ∈ X → o ∉ X → u ∈ K → o ∈ K → v ∈ K' → o ∈ K' → u ≠ v := by
    intro u v X K K' hK hK' ne o uX oX uk ok vk' ok' e
    exact common hK hK' ne u o (fun h => oX (h ▸ uX)) uk ok (e ▸ vk') ok'
  have a12 := dA (v := a2) m1 m2 n12 o1 a1A o1A (by simp [e1]) (by simp [e1]) (by simp [e2]) (by simp [e2])
  have a13 := dA (v := a3) m1 m3 n13 o2 a1A o2A (by simp [e1]) (by simp [e1]) (by simp [e3]) (by simp [e3])
  have a23 := dA (v := a3) m2 m3 n23 o3' a2A o3A (by simp [e2]) (by simp [e2]) (by simp [e3]) (by simp [e3])
  have b12 := dA (v := b2) m1 m2 n12 o1 b1B o1B (by simp [e1]) (by simp [e1]) (by simp [e2]) (by simp [e2])
  have b13 := dA (v := b3) m1 m3 n13 o2 b1B o2B (by simp [e1]) (by simp [e1]) (by simp [e3]) (by simp [e3])
  have b23 := dA (v := b3) m2 m3 n23 o3' b2B o3B (by simp [e2]) (by simp [e2]) (by simp [e3]) (by simp [e3])
  obtain ⟨a4, a5, _, hA⟩ := card_eq_two.mp (show (((A.erase a1).erase a2).erase a3).card = 2 by
    have := erase3 a1A a2A a3A a12 a13 a23; omega)
  obtain ⟨b4, b5, _, hB⟩ := card_eq_two.mp (show (((B.erase b1).erase b2).erase b3).card = 2 by
    have := erase3 b1B b2B b3B b12 b13 b23; omega)
  let g := label a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 o1 o2 o3'
  have surj : Function.Surjective g := by
    intro x
    by_cases xA : x ∈ A
    · by_cases x1 : x = a1
      · exact ⟨0, x1.symm⟩
      by_cases x2 : x = a2
      · exact ⟨1, x2.symm⟩
      by_cases x3 : x = a3
      · exact ⟨2, x3.symm⟩
      rcases mem_insert.mp (hA ▸ to_erase3 xA x1 x2 x3) with h | h
      · exact ⟨3, h.symm⟩
      · exact ⟨4, (mem_singleton.mp h).symm⟩
    by_cases xB : x ∈ B
    · by_cases x1 : x = b1
      · exact ⟨5, x1.symm⟩
      by_cases x2 : x = b2
      · exact ⟨6, x2.symm⟩
      by_cases x3 : x = b3
      · exact ⟨7, x3.symm⟩
      rcases mem_insert.mp (hB ▸ to_erase3 xB x1 x2 x3) with h | h
      · exact ⟨8, h.symm⟩
      · exact ⟨9, (mem_singleton.mp h).symm⟩
    rcases onlyO x (inO xA xB) with h | h | h
    exacts [⟨10, h.symm⟩, ⟨11, h.symm⟩, ⟨12, h.symm⟩]
  have bij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have a45 : a4 ∈ A ∧ a5 ∈ A := ⟨of_erase3 (hA ▸ mem_insert_self a4 {a5}),
    of_erase3 (hA ▸ mem_insert_of_mem (mem_singleton_self a5))⟩
  have b45 : b4 ∈ B ∧ b5 ∈ B := ⟨of_erase3 (hB ▸ mem_insert_self b4 {b5}),
    of_erase3 (hB ▸ mem_insert_of_mem (mem_singleton_self b5))⟩
  obtain ⟨c1, _, _, _⟩ := base_cards
  obtain ⟨d1, d2, d3, d4⟩ := disj_cards
  have eA := image_eq_of_labelling bij (T := F1) (X := A) (fun s hs => by
    rcases pts_F1 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [a1A, a2A, a3A, a45.1, a45.2]) (by omega)
  have eB := image_eq_of_labelling bij (T := G2) (X := B) (fun s hs => by
    rcases pts_G2 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [b1B, b2B, b3B, b45.1, b45.2]) (by omega)
  have eK1 := image_eq_of_labelling bij (T := H1) (X := K1') (fun s hs => by
    rcases pts_H1 s hs with rfl | rfl | rfl | rfl <;> simp [g, label, e1]) (by rw [d2, (shape _ m1).1])
  have eK2 := image_eq_of_labelling bij (T := H2) (X := K2') (fun s hs => by
    rcases pts_H2 s hs with rfl | rfl | rfl | rfl <;> simp [g, label, e2]) (by rw [d3, (shape _ m2).1])
  have eK3 := image_eq_of_labelling bij (T := H3) (X := K3') (fun s hs => by
    rcases pts_H3 s hs with rfl | rfl | rfl | rfl <;> simp [g, label, e3]) (by rw [d4, (shape _ m3).1])
  refine ⟨(Equiv.ofBijective g bij).symm, ?_, ?_⟩
  · rw [hF, image_insert, image_singleton, eA, eB]
  · rw [hP, image_insert, image_insert, image_singleton, eK1, eK2, eK3]

end EFLSK

