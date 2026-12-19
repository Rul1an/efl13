module
public import EFL13.Rank5Local.K8OwnerKey
public import EFL13.Rank5Local.K8RealGeometry
@[expose] public section

/-! # Van de echte sleutel naar een eigenaar op `Fin 28`

Bij precies drie niet-lege rijen: een equivalentie `a : Anchor ≃ Fin 5` (gebruikte ankers links,
ongebruikte rechts) en een eigenaar `o`. Daarvoor gelden `Represents k a o`, positieve rijen,
behouden totaalsom en matchingrijen. -/
namespace EFLK8Owners
open Finset EFLK8Index EFLK8Twelve EFLRainbow8 EFLOuter8

/-- Het anker achter een sleutelcijfer: 0 is geen anker, `digit b` is anker `b`. -/
def slot (c : Fin 6) : Option (Fin 5) :=
  if c.val = 0 then none else some ⟨c.val - 1, by have := c.isLt; omega⟩

private theorem slot_digit : ∀ b : Fin 5, slot (digit b) = some b := by decide
private theorem digit_of_slot : ∀ (c : Fin 6) (b : Fin 5), slot c = some b → c = digit b := by
  decide
private theorem digit_nz : ∀ b : Fin 5, digit b ≠ 0 := by decide

/-- **Brug.** Hebben precies drie ankers een niet-lege rij, dan bestaan `a` en `o` met
`Represents k a o`, drie positieve rijen, dezelfde totaalsom en matchingrijen. -/
theorem owner_of_key (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    (three : (univ.filter (fun i : Fin 5 => (assigned k i).Nonempty)).card = 3) :
    ∃ (a : Anchor ≃ Fin 5) (o : Owner), Represents k a o ∧ (∀ j, (row o j).Nonempty) ∧
      ∑ j, (row o j).card = ∑ i : Fin 5, (assigned k i).card ∧
      (∀ i i' j, i ≠ i' → o i = some j → o i' = some j → Disjoint (ends i) (ends i')) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin 5), U = univ.filter (fun i => (assigned k i).Nonempty) :=
    ⟨_, rfl⟩
  rw [← hU] at three
  have memU (b : Fin 5) : b ∈ U ↔ (assigned k b).Nonempty := by rw [hU]; simp
  have cU : Fintype.card {b // b ∈ U} = 3 := by rw [Fintype.card_coe]; exact three
  have cV : Fintype.card {b // ¬ b ∈ U} = 2 := by
    rw [Fintype.card_subtype_compl, cU, Fintype.card_fin]
  -- de equivalentie: gebruikte ankers links, ongebruikte rechts
  let eU : Fin 3 ≃ {b // b ∈ U} := (Fintype.equivFinOfCardEq cU).symm
  let eV : Fin 2 ≃ {b // ¬ b ∈ U} := (Fintype.equivFinOfCardEq cV).symm
  let a : Anchor ≃ Fin 5 := (Equiv.sumCongr eU eV).trans (Equiv.sumCompl (fun b => b ∈ U))
  have aL (j : Fin 3) : a (.inl j) = (eU j).val := rfl
  have aR (t : Fin 2) : a (.inr t) = (eV t).val := rfl
  have aInU (j : Fin 3) : a (.inl j) ∈ U := by rw [aL]; exact (eU j).property
  have aOut (t : Fin 2) : a (.inr t) ∉ U := by rw [aR]; exact (eV t).property
  have symmU (b : Fin 5) (hb : b ∈ U) : a.symm b = .inl (eU.symm ⟨b, hb⟩) := by
    rw [Equiv.symm_apply_eq, aL, Equiv.apply_symm_apply]
  -- de eigenaar
  let o : Owner := fun i => (slot (k (word i))).bind (fun b => (a.symm b).getLeft?)
  have inE (i : Fin 28) : word i ∈ edges := by
    rw [← listing]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have rep : Represents k a o := by
    intro i b
    constructor
    · intro hk
      have hb : b ∈ U :=
        (memU b).mpr ⟨word i, mem_filter.mpr ⟨List.mem_toFinset.mpr (inE i), hk⟩⟩
      refine ⟨eU.symm ⟨b, hb⟩, ?_, ?_⟩
      · simp only [o, hk, slot_digit, Option.bind_some, symmU b hb, Sum.getLeft?_inl]
      · rw [aL, Equiv.apply_symm_apply]
    · rintro ⟨j, hj, hab⟩
      simp only [o] at hj
      cases hs : slot (k (word i)) with
      | none => simp [hs] at hj
      | some b' =>
        rw [hs, Option.bind_some, Sum.getLeft?_eq_some_iff] at hj
        have e : b' = a (.inl j) := by rw [← hj, Equiv.apply_symm_apply]
        rw [digit_of_slot _ _ hs, e, hab]
  have ownerIff (i : Fin 28) (j : Fin 3) : o i = some j ↔ k (word i) = digit (a (.inl j)) := by
    constructor
    · intro h
      exact (rep i _).mpr ⟨j, h, rfl⟩
    · intro h
      obtain ⟨j', h', e⟩ := (rep i _).mp h
      obtain rfl : j' = j := Sum.inl.inj (a.injective e)
      exact h'
  -- rij j ligt precies boven `assigned k (a (inl j))`
  have rowImage (j : Fin 3) : (row o j).image EFLK8Index.word = assigned k (a (.inl j)) := by
    ext m
    simp only [mem_image, row, mem_filter, mem_univ, true_and, assigned, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨inE i, (ownerIff i j).mp hi⟩
    · rintro ⟨hm, hk⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (listing.symm ▸ hm)
      exact ⟨i, (ownerIff i j).mpr hk, rfl⟩
  have rowCard (j : Fin 3) : (row o j).card = (assigned k (a (.inl j))).card := by
    rw [← rowImage, card_image_of_injective _ distinguishes]
  -- (2) positieve rijen
  have rows (j : Fin 3) : (row o j).Nonempty :=
    card_pos.mp (by rw [rowCard]; exact card_pos.mpr ((memU _).mp (aInU j)))
  -- (3) totaalsom
  have sumEq : ∑ j, (row o j).card = ∑ i : Fin 5, (assigned k i).card := by
    rw [← Equiv.sum_comp a (fun i => (assigned k i).card), Fintype.sum_sum_type]
    have zero : ∑ t : Fin 2, (assigned k (a (.inr t))).card = 0 := by
      apply sum_eq_zero
      intro t _
      have h := aOut t
      rw [memU, not_nonempty_iff_eq_empty] at h
      rw [h, card_empty]
    rw [zero, add_zero]
    exact sum_congr rfl (fun j _ => rowCard j)
  -- (4) elke rij is een matching
  have match_ : ∀ i i' j, i ≠ i' → o i = some j → o i' = some j →
      Disjoint (ends i) (ends i') := by
    intro i i' j ne hi hi'
    have k1 := (ownerIff i j).mp hi
    have k2 := (ownerIff i' j).mp hi'
    have d := EFLK8KeyBudget.owner_disjoint k g (inE i) (inE i')
      (fun e => ne (distinguishes e)) (by rw [k1]; exact digit_nz _) (k1.trans k2.symm)
    rwa [points, points] at d
  exact ⟨a, o, rep, rows, sumEq, match_⟩

theorem two_unused_key (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    (limit : (keyFamily edges k).card ≤ 54)
    (three : (univ.filter (fun i : Fin 5 => (assigned k i).Nonempty)).card = 3) :
    EFL13Completion.Colorable (keyFamily edges k) := by
  obtain ⟨a,o,rep,positive,total,apart⟩ := owner_of_key k g three
  apply key_of_proper rep
  apply all_used o apart (fun j => card_pos.mpr (positive j))
  rw [total]
  exact EFLK8KeyBudget.eight_pairs k limit

end EFLK8Owners
