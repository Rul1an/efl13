module
public import EFL13.Rainbow8.Sparse
public import EFL13.Rainbow8.Capacity
@[expose] public section

/-! # Getalsvoorwaarden op de echte sleutel `k` van `keyFamily edges k`

* `key_legal`: twee verschillende paren met dezelfde niet-nul sleutel zijn disjunct (uit `LL.Space`).
* `owner_disjoint`: dezelfde uitspraak voor de eindpunten (`vertices`).
* `row_le_four`: elke rij heeft hoogstens 4 paren.
* `card_lower`, `crossings_lower`, `eight_pairs`: |F| ≤ 54 ⇒ Σ_i |assigned k i| ≥ 8. -/
namespace EFLK8KeyBudget
open Finset EFLOuter8 EFLRainbow8 EFL13Completion

/-- Legaliteit uit de ruimte, zoals in `key_sparse`. -/
theorem key_legal (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k)) :
    ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0 :=
  fun _ hm _ hn => disjoint_digits (all_bound space68 inAtlas) g (all_owner inAtlas k g) hm hn

/-- Disjuncte eindpunten binnen één eigenaar. -/
theorem owner_disjoint (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    {m n : Nat} (hm : m ∈ edges) (hn : n ∈ edges) (ne : m ≠ n) (nz : k m ≠ 0) (eq : k m = k n) :
    Disjoint (vertices m) (vertices n) := by
  have z := key_legal k g m hm n hn ne nz eq
  apply disjoint_left.mpr
  intro x hx hy
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have bad := congrArg (fun v : Nat => v.testBit x.val) z
  simp [a, b] at bad

/-- Elke rij is een matching in K₈, dus heeft hoogstens 4 paren (het `bound` uit `sparse_count`). -/
theorem row_le_four (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k)) (i : Fin 5) :
    (assigned k i).card ≤ 4 := by
  have legal := key_legal k g
  obtain ⟨row,hr,sub⟩ := extend (assigned k i) (fun _ hm => List.mem_toFinset.mp (mem_filter.mp hm).1) (by
    intro a ha b hb
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,EFLRainbow8.compatible]
    · have nz : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
      simp [EFLRainbow8.compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq nz (ka.trans kb.symm)])
  have sz : ∀ row ∈ perfects, row.2.toFinset.card = 4 := by decide +kernel
  exact (card_le_card (fun m hm => List.mem_toFinset.mpr (sub m hm))).trans (sz row hr).le

private theorem twoV : ∀ m ∈ edges, (vertices m).card = 2 := by decide +kernel
private theorem twoD : ∀ m ∈ edges, (EFLMask.decode 8 m).card = 2 := by decide +kernel
private theorem crossInj : ∀ a x b y, cross a x = cross b y → a = b ∧ x = y := by decide +kernel
private theorem baseFive : EFLOuter8.base.card = 5 := by decide +kernel
private theorem edgesCard : edges.toFinset.card = 28 := by decide +kernel

/-- L, de 28 opgetilde paren en de kruisparen zijn verschillende lijnen van de familie. -/
theorem card_lower (k : Nat → Fin 6) : 29 + (crossings k).card ≤ (keyFamily edges k).card := by
  classical
  have bound : ∀ m ∈ edges, m < 256 := by decide +kernel
  have liftInj (m n : Nat) (hm : m ∈ edges) (hn : n ∈ edges) (c d : Fin 6)
      (e : lifted m c = lifted n d) : m = n := by
    have h := congrArg (cut outPoint) e
    rw [cut_lifted, cut_lifted] at h
    rw [← EFLMask.mask_decode (n := 8) (bound m hm), ← EFLMask.mask_decode (n := 8) (bound n hn), h]
  have liftCross (m : Nat) (hm : m ∈ edges) (c : Fin 6) (a : Fin 5) (x : Pt)
      (e : lifted m c = cross a x) : False := by
    have h := congrArg (fun M => (cut outPoint M).card) e
    simp only [cut_lifted, cut_cross, twoD m hm] at h
    omega
  have liftBase (m : Nat) (hm : m ∈ edges) (c : Fin 6) (e : lifted m c = EFLOuter8.base) : False := by
    have h := congrArg Finset.card e
    rw [card_lifted, weight, twoD m hm, baseFive] at h
    split at h <;> omega
  have crossBase (a : Fin 5) (x : Pt) (e : cross a x = EFLOuter8.base) : False := by
    have h := congrArg Finset.card e
    rw [cross_size, baseFive] at h
    omega
  let S2 := edges.toFinset.image (fun m => lifted m (k m))
  let S3 := (crossings k).image (fun e => cross e.1 e.2)
  have c2 : S2.card = 28 := by
    rw [card_image_of_injOn, edgesCard]
    intro m hm n hn e
    exact liftInj m n (List.mem_toFinset.mp hm) (List.mem_toFinset.mp hn) _ _ e
  have c3 : S3.card = (crossings k).card :=
    card_image_of_injective _ (fun e d h => Prod.ext (crossInj _ _ _ _ h).1 (crossInj _ _ _ _ h).2)
  have disj : Disjoint S2 S3 := by
    apply disjoint_left.mpr
    intro M h2 h3
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h2
    obtain ⟨e, _, he⟩ := mem_image.mp h3
    exact liftCross m (List.mem_toFinset.mp hm) _ _ _ he.symm
  have nb : EFLOuter8.base ∉ S2 ∪ S3 := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨m, hm, e⟩ := mem_image.mp h
      exact liftBase m (List.mem_toFinset.mp hm) _ e
    · obtain ⟨e, _, he⟩ := mem_image.mp h
      exact crossBase _ _ he
  have sub : insert EFLOuter8.base (S2 ∪ S3) ⊆ keyFamily edges k := by
    intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact (raw_cases edges bound k _).mpr (.inl rfl)
    rcases mem_union.mp hM with h | h
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp h
      exact (raw_cases edges bound k _).mpr (.inr (.inl ⟨m, List.mem_toFinset.mp hm, rfl⟩))
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact (raw_cases edges bound k _).mpr (.inr (.inr ⟨e.1, e.2, (mem_filter.mp he).2, rfl⟩))
  have c := card_le_card sub
  rw [card_insert_of_notMem nb, card_union_of_disjoint disj, c2, c3] at c
  omega

/-- Anker a mist hoogstens de 2·|assigned k a| punten op zijn paren. -/
theorem crossings_lower (k : Nat → Fin 6) :
    40 ≤ (crossings k).card + 2 * ∑ i : Fin 5, (assigned k i).card := by
  classical
  have per (a : Fin 5) :
      8 ≤ ((crossings k).filter (fun e => e.1 = a)).card + 2 * (assigned k a).card := by
    let U := (assigned k a).biUnion vertices
    have hU : U.card ≤ 2 * (assigned k a).card := by
      refine card_biUnion_le.trans ?_
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun m hm => (twoV m (List.mem_toFinset.mp (mem_filter.mp hm).1)).le
    have sub : (univ \ U).image (fun x => (a, x)) ⊆ (crossings k).filter (fun e => e.1 = a) := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      have hxU : x ∉ U := (mem_sdiff.mp hx).2
      change (!edges.any fun n => (k n).val == a.val+1 && n.testBit x.val) = true
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro n hn h
      obtain ⟨kn, bn⟩ := Bool.and_eq_true_iff.mp h
      apply hxU
      exact mem_biUnion.mpr ⟨n, mem_filter.mpr ⟨List.mem_toFinset.mpr hn,
        Fin.ext (beq_iff_eq.mp kn)⟩, mem_filter.mpr ⟨mem_univ _, bn⟩⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)] at c
    have s := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ, Fintype.card_fin] at s
    omega
  have fib := card_eq_sum_card_fiberwise (s := crossings k) (t := (univ : Finset (Fin 5)))
    (f := Prod.fst) (fun _ _ => mem_univ _)
  have tot := sum_le_sum (s := (univ : Finset (Fin 5))) (fun a _ => per a)
  rw [sum_add_distrib, ← mul_sum, ← fib] at tot
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at tot
  omega

/-- **Ondergrens.** Bij hoogstens 54 lijnen dragen de ankers samen minstens 8 buitenparen. -/
theorem eight_pairs (k : Nat → Fin 6) (limit : (keyFamily edges k).card ≤ 54) :
    8 ≤ ∑ i : Fin 5, (assigned k i).card := by
  have a := card_lower k
  have b := crossings_lower k
  omega

end EFLK8KeyBudget
