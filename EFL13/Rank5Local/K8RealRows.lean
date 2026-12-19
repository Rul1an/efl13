module
public import EFL13.Rank5Local.K8ThreeGraph
@[expose] public section

/-! # Van de sleutel `k` naar de geometrische hypothesen op de basislijn

* `base_mem`, `key_pairs`: de basis ligt in de familie en elke kern-lijn heeft 2 buitenpunten.
* `thru_anchor`, `r_anchor`: `LL.r F base (anchor i) = |assigned k i|`.
* `unused_count`: telling over de basislijn = telling over `Fin 5` (ankerbijectie).
* `key_three`, `key_one`, `key_one_of_count`: ingang naar `threeUnusedCase` en
  `oneUnusedPairProjection`. -/
namespace EFLK8KeyGeometry
open Finset EFLOuter8 EFLRainbow8 EFLMask

private theorem bound : ∀ m ∈ edges, m < 256 := by decide +kernel
private theorem twoD : ∀ m ∈ edges, (decode 8 m).card = 2 := by decide +kernel
theorem baseCard : base.card = 5 := by decide +kernel
theorem anchorInj : Function.Injective anchor := by decide +kernel

theorem base_mem (k : Nat → Fin 6) : EFLOuter8.base ∈ keyFamily edges k :=
  (raw_cases edges bound k _).mpr (.inl rfl)

/-- Het buitendeel van een lijn telt zoveel punten als zijn snede. -/
theorem sdiff_card (M : LL.Line) : (M \ base).card = (cut outPoint M).card := by
  rw [← cuts, card_map]

theorem lifted_sdiff (m : Nat) (hm : m ∈ edges) (c : Fin 6) : (lifted m c \ base).card = 2 := by
  rw [sdiff_card, cut_lifted, twoD m hm]

theorem cross_sdiff (a : Fin 5) (x : Pt) : (cross a x \ base).card = 1 := by
  rw [sdiff_card, cut_cross]

/-- Elke lijn in `Anc ∪ Out` is een opgetild paar met precies 2 buitenpunten. -/
theorem key_pairs (k : Nat → Fin 6) : EFLK8Star.pairSystem (keyFamily edges k) base := by
  intro M hM
  have mf : M ∈ keyFamily edges k := by
    rcases mem_union.mp hM with h | h <;> exact (mem_filter.mp h).1
  rcases (raw_cases edges bound k M).mp mf with rfl | ⟨m, hm, rfl⟩ | ⟨a, x, _, rfl⟩
  · exfalso
    rcases mem_union.mp hM with h | h
    · exact (mem_filter.mp h).2.1 rfl
    · exact disjoint_left.mp (mem_filter.mp h).2 (anchor_in 0) (anchor_in 0)
  · exact lifted_sdiff m hm _
  · exfalso
    rcases mem_union.mp hM with h | h
    · have two := (mem_filter.mp h).2.2.2
      rw [cross_sdiff] at two
      omega
    · exact disjoint_left.mp (mem_filter.mp h).2 (mem_insert_self _ _) (anchor_in a)

/-- De verankerde lijnen door anker i zijn precies de opgetilde paren van rij i. -/
theorem thru_anchor (k : Nat → Fin 6) (i : Fin 5) :
    LL.thru (LL.Anc (keyFamily edges k) base) (anchor i) =
      (assigned k i).image (fun m => lifted m (k m)) := by
  ext M
  simp only [LL.mem_thru, LL.Anc, mem_filter, mem_image, assigned, List.mem_toFinset]
  constructor
  · rintro ⟨⟨mf, ne, -, two⟩, ha⟩
    rcases (raw_cases edges bound k M).mp mf with rfl | ⟨m, hm, rfl⟩ | ⟨a, x, _, rfl⟩
    · exact (ne rfl).elim
    · exact ⟨m, ⟨hm, Fin.ext ((hit_anchor m (k m) i).mp ha)⟩, rfl⟩
    · rw [cross_sdiff] at two
      omega
  · rintro ⟨m, ⟨hm, hk⟩, rfl⟩
    have ha : anchor i ∈ lifted m (k m) := (hit_anchor m (k m) i).mpr (by rw [hk]; rfl)
    refine ⟨⟨(raw_cases edges bound k _).mpr (.inr (.inl ⟨m, hm, rfl⟩)), ?_, ?_, ?_⟩, ha⟩
    · intro e
      have h := lifted_sdiff m hm (k m)
      simp [e] at h
    · exact not_disjoint_iff.mpr ⟨anchor i, ha, anchor_in i⟩
    · rw [lifted_sdiff m hm]

/-- **Ankergraad.** `LL.r (keyFamily edges k) base (anchor i) = |assigned k i|`. -/
theorem r_anchor (k : Nat → Fin 6) (i : Fin 5) :
    LL.r (keyFamily edges k) base (anchor i) = (assigned k i).card := by
  unfold LL.r
  rw [thru_anchor, card_image_of_injOn]
  intro m hm n hn e
  have h := congrArg (cut outPoint) e
  simp only [cut_lifted] at h
  have hm' := List.mem_toFinset.mp (mem_filter.mp (Finset.mem_coe.mp hm)).1
  have hn' := List.mem_toFinset.mp (mem_filter.mp (Finset.mem_coe.mp hn)).1
  rw [← mask_decode (n := 8) (bound m hm'), ← mask_decode (n := 8) (bound n hn'), h]

/-- **Ankerbijectie en telling.** Een eigenschap van de ankergraad telt op de basislijn even vaak
als de bijbehorende eigenschap van de rijgrootte op `Fin 5`. -/
theorem unused_count (k : Nat → Fin 6) (P : ℕ → Prop) [DecidablePred P] :
    (base.filter (fun a => P (LL.r (keyFamily edges k) base a))).card =
      (univ.filter (fun i : Fin 5 => P (assigned k i).card)).card := by
  classical
  have e : base.filter (fun a => P (LL.r (keyFamily edges k) base a)) =
      (univ.filter (fun i : Fin 5 => P (assigned k i).card)).image anchor := by
    ext z
    constructor
    · intro h
      obtain ⟨zb, hz⟩ := mem_filter.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp (anchors ▸ zb)
      rw [r_anchor] at hz
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨anchor_in i, ?_⟩
      rw [r_anchor]
      exact (mem_filter.mp hi).2
  rw [e, card_image_of_injective _ anchorInj]

/-- Minstens drie lege rijen geven `threeUnusedCase`. -/
theorem key_three (k : Nat → Fin 6) (limit : (keyFamily edges k).card ≤ 54)
    (three : 3 ≤ (univ.filter (fun i : Fin 5 => (assigned k i).card = 0)).card) :
    Erdos19.threeUnusedCase (keyFamily edges k) :=
  ⟨limit, base, base_mem k, baseCard, key_pairs k,
    calc 3 ≤ _ := three
      _ = _ := (unused_count k (fun n => n = 0)).symm⟩

/-- Precies één lege rij u geeft `oneUnusedPairProjection`. -/
theorem key_one (k : Nat → Fin 6) (limit : (keyFamily edges k).card ≤ 54) (u : Fin 5)
    (hu : (assigned k u).card = 0) (others : ∀ i, i ≠ u → (assigned k i).card ≠ 0) :
    Erdos19.oneUnusedPairProjection (keyFamily edges k) := by
  refine ⟨limit, base, base_mem k, baseCard, key_pairs k, anchor u, anchor_in u, ?_, ?_⟩
  · rw [r_anchor]
    exact hu
  · intro a ha ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp (anchors ▸ ha)
    rw [r_anchor]
    exact others i (fun e => ne (congrArg anchor e))

/-- Dezelfde ingang vanuit de telling "precies één lege rij". -/
theorem key_one_of_count (k : Nat → Fin 6) (limit : (keyFamily edges k).card ≤ 54)
    (one : (univ.filter (fun i : Fin 5 => (assigned k i).card = 0)).card = 1) :
    Erdos19.oneUnusedPairProjection (keyFamily edges k) := by
  obtain ⟨u, hu⟩ := card_eq_one.mp one
  have mem (i : Fin 5) : (assigned k i).card = 0 ↔ i = u := by
    have h := congrArg (i ∈ ·) hu
    simpa using h
  exact key_one k limit u ((mem u).mpr rfl) (fun i ne h => ne ((mem i).mp h))

end EFLK8KeyGeometry
