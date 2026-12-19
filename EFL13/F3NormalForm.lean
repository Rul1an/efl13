module
public import EFL13.F3Normal
@[expose] public section

/-! Every linear family on thirteen points with exactly three fives, `q ∈ {1,2,3}` quads and
no longer lines is carried to the standard configuration `std q` by a permutation. -/
namespace EFLF3
open Finset

/-- The private points of a five, listed so that the first `q` lie on the quads `K i`. -/
theorem privates {X : Finset (Fin 13)} (cX : X.card = 5) {u v z : Fin 13} (uX : u ∈ X)
    (vX : v ∈ X) (uv : u ≠ v) (zX : z ∉ X) {q : ℕ} (hq : q ≤ 3) {K : Fin 3 → Finset (Fin 13)}
    (k : Fin 3 → Fin 13) (kK : ∀ i : Fin 3, i.val < q → k i ∈ K i)
    (kX : ∀ i : Fin 3, i.val < q → k i ∈ X) (ku : ∀ i : Fin 3, i.val < q → k i ≠ u)
    (kv : ∀ i : Fin 3, i.val < q → k i ≠ v) (zK : ∀ i : Fin 3, i.val < q → z ∈ K i)
    (sep : ∀ i j : Fin 3, i.val < q → j.val < q → i ≠ j → (K i ∩ K j).card ≤ 1) :
    ∃ p : Fin 3 → Fin 13, (∀ i : Fin 3, i.val < q → p i = k i) ∧ (∀ i, p i ∈ X) ∧
      ∀ x ∈ X, x ≠ u → x ≠ v → ∃ i, p i = x := by
  have three : ((X.erase u).erase v).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨uv.symm, vX⟩), card_erase_of_mem uX, cX]
  have hk : ∀ i : Fin 3, i.val < q → k i ∈ (X.erase u).erase v := fun i hi =>
    mem_erase.mpr ⟨kv i hi, mem_erase.mpr ⟨ku i hi, kX i hi⟩⟩
  have inj : ∀ i j : Fin 3, i.val < q → j.val < q → k i = k j → i = j := by
    intro i j hi hj e
    by_contra ne
    have zk : k i ≠ z := fun h => zX (h ▸ kX i hi)
    have := two_le_inter zk (kK i hi) (zK i hi) (e ▸ kK j hj) (zK j hj)
    have := sep i j hi hj ne
    omega
  obtain ⟨p, pk, pP, onto⟩ := extend three hq k hk inj
  refine ⟨p, pk, fun i => mem_of_mem_erase (mem_of_mem_erase (pP i)), fun x hx xu xv => ?_⟩
  exact onto x (mem_erase.mpr ⟨xv, mem_erase.mpr ⟨xu, hx⟩⟩)

theorem normal_form {Q : Fam} (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : (Q.filter (fun L => L.card = 5)).card = 3)
    {q : ℕ} (hq : 1 ≤ q ∧ q ≤ 3) (quads : (Q.filter (fun L => L.card = 4)).card = q) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ L ∈ Q, 4 ≤ L.card → L.image e ∈ std q) ∧
      ∀ S ∈ std q, ∃ L ∈ Q, L.image e = S := by
  obtain ⟨A, B, C, nAB, nAC, nBC, hF⟩ := card_eq_three.mp fives
  have fiveMem : ∀ X ∈ ({A, B, C} : Fam), X ∈ Q ∧ X.card = 5 := fun X hx =>
    mem_filter.mp (hF ▸ hx)
  obtain ⟨qA, cA⟩ := fiveMem A (by simp)
  obtain ⟨qB, cB⟩ := fiveMem B (by simp)
  obtain ⟨qC, cC⟩ := fiveMem C (by simp)
  obtain ⟨K, Kmem, Kinj, Kall⟩ := enum quads hq
  have Kq : ∀ i : Fin 3, i.val < q → K i ∈ Q ∧ (K i).card = 4 := fun i hi =>
    mem_filter.mp (Kmem i hi)
  have meet : ∀ i : Fin 3, i.val < q →
      (K i ∩ A).card ≤ 1 ∧ (K i ∩ B).card ≤ 1 ∧ (K i ∩ C).card ≤ 1 := by
    intro i hi
    obtain ⟨kq, kc⟩ := Kq i hi
    have ne : ∀ X : Finset (Fin 13), X.card = 5 → K i ≠ X := fun X h e => by rw [e] at kc; omega
    exact ⟨linear _ kq _ qA (ne A cA), linear _ kq _ qB (ne B cB), linear _ kq _ qC (ne C cC)⟩
  have h0 : (0 : Fin 3).val < q := by simp; omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A ∪ B ∪ C := by
    by_contra! h
    obtain ⟨m1, m2, m3⟩ := meet 0 h0
    have sub : K 0 ⊆ (K 0 ∩ A) ∪ (K 0 ∩ B) ∪ (K 0 ∩ C) := by
      intro x hx
      have := h x
      simp only [mem_union, mem_inter] at this ⊢
      tauto
    have u1 := card_union_le ((K 0 ∩ A) ∪ (K 0 ∩ B)) (K 0 ∩ C)
    have u2 := card_union_le (K 0 ∩ A) (K 0 ∩ B)
    have := card_le_card sub
    have := (Kq 0 h0).2
    omega
  obtain ⟨tAB, tAC, tBC, _, none⟩ :=
    triangle cA cB cC (linear A qA B qB nAB) (linear A qA C qC nAC) (linear B qB C qC nBC) hz
  have out : ∀ x, x ∉ A ∪ B ∪ C → x = z := by
    intro x hx
    by_contra ne
    have sub : A ∪ B ∪ C ⊆ (univ.erase z).erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => hx (e ▸ hy), mem_erase.mpr ⟨fun e => hz (e ▸ hy), mem_univ y⟩⟩
    have := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne, mem_univ x⟩), card_erase_of_mem (mem_univ z),
      card_univ, Fintype.card_fin] at this
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter (A ∪ B) C
    have := card_le_card (show (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) from
      (union_inter_distrib_right A B C).le)
    have := card_union_le (A ∩ C) (B ∩ C)
    omega
  obtain ⟨a, ha⟩ := card_eq_one.mp tAB
  obtain ⟨b, hb⟩ := card_eq_one.mp tAC
  obtain ⟨c, hc⟩ := card_eq_one.mp tBC
  have aAB := mem_inter.mp (ha ▸ mem_singleton_self a)
  have bAC := mem_inter.mp (hb ▸ mem_singleton_self b)
  have cBC := mem_inter.mp (hc ▸ mem_singleton_self c)
  have ab : a ≠ b := fun e => none a aAB.1 aAB.2 (e ▸ bAC.2)
  have ac : a ≠ c := fun e => none c (e ▸ aAB.1) cBC.1 cBC.2
  have bc : b ≠ c := fun e => none b bAC.1 (e ▸ cBC.1) bAC.2
  have shape := fun i hi => quad_shape (Kq i hi).2 (meet i hi).1 (meet i hi).2.1 (meet i hi).2.2 out
  have pick : ∀ X : Finset (Fin 13), (∀ i : Fin 3, i.val < q → (K i ∩ X).card = 1) →
      ∃ k : Fin 3 → Fin 13, ∀ i : Fin 3, i.val < q → K i ∩ X = {k i} := by
    intro X h
    have : ∀ i : Fin 3, ∃ x, i.val < q → K i ∩ X = {x} := fun i =>
      if hi : i.val < q then (card_eq_one.mp (h i hi)).imp (fun _ e _ => e)
      else ⟨z, fun h => absurd h hi⟩
    choose k hk using this
    exact ⟨k, hk⟩
  obtain ⟨kA, hkA⟩ := pick A (fun i hi => (shape i hi).2.1)
  obtain ⟨kB, hkB⟩ := pick B (fun i hi => (shape i hi).2.2.1)
  obtain ⟨kC, hkC⟩ := pick C (fun i hi => (shape i hi).2.2.2)
  have priv := fun i hi => quad_private (Kq i hi).2 out (hkA i hi) (hkB i hi) (hkC i hi)
  have inK : ∀ {X : Finset (Fin 13)} {k : Fin 3 → Fin 13}, (∀ i : Fin 3, i.val < q → K i ∩ X = {k i}) →
      ∀ i : Fin 3, i.val < q → k i ∈ K i ∧ k i ∈ X := fun h i hi =>
    mem_inter.mp ((h i hi) ▸ mem_singleton_self _)
  have sep : ∀ i j : Fin 3, i.val < q → j.val < q → i ≠ j → (K i ∩ K j).card ≤ 1 :=
    fun i j hi hj ne => linear _ (Kq i hi).1 _ (Kq j hj).1 (fun e => ne (Kinj i j hi hj e))
  have zK := fun i hi => (shape i hi).1
  have zA : z ∉ A := fun h => hz (by simp [h])
  have zB : z ∉ B := fun h => hz (by simp [h])
  have zC : z ∉ C := fun h => hz (by simp [h])
  obtain ⟨pA, pAk, pAA, ontoA⟩ := privates cA aAB.1 bAC.1 ab zA hq.2 kA (fun i hi => (inK hkA i hi).1)
    (fun i hi => (inK hkA i hi).2) (fun i hi e => (priv i hi).1 (e ▸ aAB.2))
    (fun i hi e => (priv i hi).2.1 (e ▸ bAC.2)) zK sep
  obtain ⟨pB, pBk, pBB, ontoB⟩ := privates cB aAB.2 cBC.1 ac zB hq.2 kB (fun i hi => (inK hkB i hi).1)
    (fun i hi => (inK hkB i hi).2) (fun i hi e => (priv i hi).2.2.1 (e ▸ aAB.1))
    (fun i hi e => (priv i hi).2.2.2.1 (e ▸ cBC.2)) zK sep
  obtain ⟨pC, pCk, pCC, ontoC⟩ := privates cC bAC.2 cBC.2 bc zC hq.2 kC (fun i hi => (inK hkC i hi).1)
    (fun i hi => (inK hkC i hi).2) (fun i hi e => (priv i hi).2.2.2.2.1 (e ▸ bAC.1))
    (fun i hi e => (priv i hi).2.2.2.2.2 (e ▸ cBC.1)) zK sep
  obtain ⟨e, eA, eB, eC, eK⟩ := realize (K := K) (q := q) cA cB cC (fun i hi => (Kq i hi).2)
    aAB.1 aAB.2 bAC.1 bAC.2 cBC.1 cBC.2 pAA pBB pCC
    (fun i hi => (pAk i hi).symm ▸ (inK hkA i hi).1) (fun i hi => (pBk i hi).symm ▸ (inK hkB i hi).1)
    (fun i hi => (pCk i hi).symm ▸ (inK hkC i hi).1) zK (by
      intro x
      by_cases hx : x ∈ A ∪ B ∪ C
      swap
      · exact Or.inl (out x hx)
      right
      simp only [mem_union] at hx
      rcases hx with (xA | xB) | xC
      · by_cases xa : x = a
        · exact Or.inl xa
        by_cases xb : x = b
        · exact Or.inr (Or.inl xb)
        obtain ⟨i, rfl⟩ := ontoA x xA xa xb
        exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · by_cases xa : x = a
        · exact Or.inl xa
        by_cases xc : x = c
        · exact Or.inr (Or.inr (Or.inl xc))
        obtain ⟨i, rfl⟩ := ontoB x xB xa xc
        exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · by_cases xb : x = b
        · exact Or.inr (Or.inl xb)
        by_cases xc : x = c
        · exact Or.inr (Or.inr (Or.inl xc))
        obtain ⟨i, rfl⟩ := ontoC x xC xb xc
        exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩)))
  refine ⟨e, fun L hl big => ?_, fun S hS => ?_⟩
  · have := cap L hl
    by_cases five : L.card = 5
    · have : L ∈ ({A, B, C} : Fam) := hF ▸ mem_filter.mpr ⟨hl, five⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact mem_std.mpr ⟨0, by omega, eA.symm⟩
      · exact mem_std.mpr ⟨1, by omega, eB.symm⟩
      · exact mem_std.mpr ⟨2, by omega, eC.symm⟩
    · obtain ⟨i, hi, rfl⟩ := Kall L (mem_filter.mpr ⟨hl, by omega⟩)
      exact mem_std.mpr ⟨3 + i.val, by omega, (eK i hi).symm⟩
  · obtain ⟨j, hj, rfl⟩ := mem_std.mp hS
    by_cases j0 : j = 0
    · exact ⟨A, qA, j0 ▸ eA⟩
    by_cases j1 : j = 1
    · exact ⟨B, qB, j1 ▸ eB⟩
    by_cases j2 : j = 2
    · exact ⟨C, qC, j2 ▸ eC⟩
    have hi : (⟨j - 3, by omega⟩ : Fin 3).val < q := by simp only; omega
    refine ⟨K ⟨j - 3, by omega⟩, (Kq _ hi).1, ?_⟩
    rw [eK _ hi]
    congr 1
    simp only
    omega

end EFLF3

