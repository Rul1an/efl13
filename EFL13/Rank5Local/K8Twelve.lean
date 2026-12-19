module
public import EFL13.Rank5Local.K8PairHall
public import EFL13.Rank5Local.K8LineCount
@[expose] public section

/-! # De twaalf paarklassen rond de canonieke vrije factor F₀ = {04, 15, 26, 37}

Delen {t, t+4}. Blok k koppelt de vier kanten van een linkerdeelpaar aan die van een
rechterdeelpaar. Linker- en rechterkanten liggen in disjuncte delen. `partners` kiest per blok
een permutatie zodat geen eigenaar twee kanten in één klasse krijgt. -/
namespace EFLK8Twelve
open Finset

abbrev ends := EFLK8LineCount.ends

def F0 : Finset (Fin 28) := {3, 10, 16, 21}
def part : Fin 4 → Finset (Fin 8) := ![{0,4}, {1,5}, {2,6}, {3,7}]
def F0edge : Fin 4 → Fin 28 := ![3, 10, 16, 21]

def L : Fin 3 → Fin 4 → Fin 28 := ![![0,4,9,22], ![1,5,14,23], ![2,6,18,24]]
def R : Fin 3 → Fin 4 → Fin 28 := ![![13,17,20,27], ![8,12,19,26], ![7,11,15,25]]

/-! ## Tabelfeiten, door de kernel gecontroleerd -/
theorem f0_parts : ∀ t, ends (F0edge t) = part t := by decide +kernel
theorem f0_set : F0 = univ.image F0edge := by decide +kernel
theorem cross : ∀ k x y, Disjoint (ends (L k x)) (ends (R k y)) := by decide +kernel
theorem smallL : ∀ (k : Fin 3) (S : Finset (Fin 4)),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ends (L k x)) (ends (L k y))) → S.card ≤ 2 := by
  decide +kernel
theorem smallR : ∀ (k : Fin 3) (S : Finset (Fin 4)),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ends (R k x)) (ends (R k y))) → S.card ≤ 2 := by
  decide +kernel
theorem Linj : ∀ k x k' x', L k x = L k' x' → k = k' ∧ x = x' := by decide +kernel
theorem Rinj : ∀ k x k' x', R k x = R k' x' → k = k' ∧ x = x' := by decide +kernel
theorem LR : ∀ k x k' y, L k x ≠ R k' y := by decide +kernel
theorem outside : ∀ k x, L k x ∉ F0 ∧ R k x ∉ F0 := by decide +kernel
theorem cover : ∀ i : Fin 28, i ∉ F0 → ∃ k x, i = L k x ∨ i = R k x := by decide +kernel
theorem blockCount : ∀ (v : Fin 8) (k : Fin 3),
    (univ.filter (fun x => v ∈ ends (L k x))).card +
      (univ.filter (fun y => v ∈ ends (R k y))).card = 2 := by decide +kernel
theorem oneSide : ∀ (v : Fin 8) (k : Fin 3),
    (∀ x, v ∉ ends (L k x)) ∨ (∀ y, v ∉ ends (R k y)) := by decide +kernel

/-- **Twaalf klassen.** Hebben kanten met dezelfde eigenaar disjuncte eindpunten (elke eigenaar
is een matching), dan zijn er permutaties `p k` zodat:
de klassen `{L k x, R k (p k x)}` uit twee disjuncte kanten bestaan, elke eigenaar regenboog is,
de 24 kanten buiten F₀ elk precies één klasse krijgen, en elk punt in elk blok precies twee
klassen raakt. Het punt raakt dus 6 klassen en mist er 6. -/
theorem twelve {α : Type*} [DecidableEq α] (own : Fin 28 → Option α)
    (disj : ∀ i j a, i ≠ j → own i = some a → own j = some a → Disjoint (ends i) (ends j)) :
    ∃ p : Fin 3 → Equiv.Perm (Fin 4),
      (∀ k x, Disjoint (ends (L k x)) (ends (R k (p k x)))) ∧
      (∀ k x a, own (L k x) = some a → own (R k (p k x)) ≠ some a) ∧
      (∀ i, i ∉ F0 → ∃ k x, i = L k x ∨ i = R k (p k x)) ∧
      (∀ k x k' x', (L k x = L k' x' ∨ R k (p k x) = R k' (p k' x')) → k = k' ∧ x = x') ∧
      (∀ k x k' x', L k x ≠ R k' (p k' x')) ∧
      (∀ v k, (univ.filter (fun x => v ∈ ends (L k x) ∨ v ∈ ends (R k (p k x)))).card = 2) := by
  classical
  -- per blok een permutatie uit partners
  have lc (k : Fin 3) (a : α) : (univ.filter (fun x => own (L k x) = some a)).card ≤ 2 := by
    apply smallL k
    intro x hx y hy ne
    exact disj _ _ a (fun h => ne (Linj k x k y h).2) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have rc (k : Fin 3) (a : α) : (univ.filter (fun y => own (R k y) = some a)).card ≤ 2 := by
    apply smallR k
    intro x hx y hy ne
    exact disj _ _ a (fun h => ne (Rinj k x k y h).2) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hp : ∀ k : Fin 3, ∃ q : Equiv.Perm (Fin 4),
      ∀ x a, own (L k x) = some a → own (R k (q x)) ≠ some a :=
    fun k => EFLK8PairHall.partners (fun x => own (L k x)) (fun y => own (R k y)) (lc k) (rc k)
  choose p hp using hp
  have permCard (k : Fin 3) (Q : Fin 4 → Prop) [DecidablePred Q] :
      (univ.filter (fun x => Q (p k x))).card = (univ.filter Q).card := by
    rw [← card_map (p k).toEmbedding]
    congr 1
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨(p k).symm y, by simpa using hy, by simp⟩
  refine ⟨p, fun k x => cross k x (p k x), hp, ?_, ?_, ?_, ?_⟩
  · -- elke kant buiten F₀ ligt in een klasse
    intro i hi
    obtain ⟨k, x, h | h⟩ := cover i hi
    · exact ⟨k, x, Or.inl h⟩
    · exact ⟨k, (p k).symm x, Or.inr (by simp [h])⟩
  · -- klassen zijn verschillend
    intro k x k' x' h
    rcases h with h | h
    · exact Linj k x k' x' h
    · obtain ⟨rfl, hx⟩ := Rinj _ _ _ _ h
      exact ⟨rfl, (p k).injective hx⟩
  · intro k x k' x'
    exact LR k x k' (p k' x')
  · -- per blok raakt elk punt precies twee klassen
    intro v k
    have bc := blockCount v k
    rcases oneSide v k with hL | hR
    · have e : univ.filter (fun x => v ∈ ends (L k x) ∨ v ∈ ends (R k (p k x))) =
          univ.filter (fun x => v ∈ ends (R k (p k x))) :=
        filter_congr (fun x _ => by simp [hL x])
      have z : (univ.filter (fun x => v ∈ ends (L k x))).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun x _ => hL x))
      rw [e, permCard k (fun y => v ∈ ends (R k y))]
      omega
    · have e : univ.filter (fun x => v ∈ ends (L k x) ∨ v ∈ ends (R k (p k x))) =
          univ.filter (fun x => v ∈ ends (L k x)) :=
        filter_congr (fun x _ => by simp [hR (p k x)])
      have z : (univ.filter (fun y => v ∈ ends (R k y))).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun y _ => hR y))
      rw [e]
      omega

end EFLK8Twelve
