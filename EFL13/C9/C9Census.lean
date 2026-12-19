module
public import EFL13.C9.C9Aansluiting
public import Mathlib.Data.Finset.Sort
@[expose] public section

/-!
# c9: van de oorspronkelijke censuscategorie naar de kleuring

Claude Opus 5.5, 6 december 2026. Privé. Opdracht: `paper-dossier/OPDRACHT-C9-CENSUS.md`.

De censusbegrippen uit `claude-rang6-lokaal/telling/census.c` en `driehoek/zoek.c`, in
`LL`-termen voor een lineaire ruimte `F` met een lijn `L`:

| census              | hier                    |
|---------------------|-------------------------|
| S7-lijn             | lijn van `Hp F L` ≠ `L` |
| klasse met anker a  | ankerpunt a met `r F L a ≥ 1` |
| `ccnt[g]`           | `LL.r F L a`            |
| `o[x]`              | `LL.o F L x`            |
| `kap[x]`            | `kap F L x`             |
| `cmask[g] ∋ x`      | `covered F L a x`       |
| `need`              | `need F L a x = r + o − 6` |
| `pi`, `kp`, `K`, `u` | `Pi`, `copyPts`, `K`, `u` |
| `np` (N′)           | `censusN' F L M`        |
| `cat[9]`            | `C9 F L`                |
| `cat[4]`            | `C4 F L`                |

De definitie van `C9` noemt x₀, W, T noch `nPrime`: die worden afgeleid. `spill` is een
eigenschap van een gekozen kleuring (`LL.spill6`) en komt in de categorie zelf niet voor.
-/

namespace EFL13C9Census
open Finset LL EFL13C9Aansluiting

section Defs
variable (F : Finset Line) (L : Line)

/-- census `kap[x]`: lijnen van `Hp F L` ≠ `L` door `x` die geen onverankerde 2-lijn zijn. -/
def kap (x : P) : ℕ :=
  ((Hp F L).filter (fun N => N ≠ L ∧ x ∈ N ∧ ¬ (N ∈ Out F L ∧ N.card = 2))).card

/-- census `cmask[g] >> x & 1`: `x` ligt op een verankerde lijn van de klasse met anker `a`. -/
def covered (a x : P) : Prop := ∃ N ∈ Anc F L, a ∈ N ∧ x ∈ N

instance (a x : P) : Decidable (covered F L a x) := by unfold covered; infer_instance

/-- census `need = ccnt[g] + o[x] − 6`. -/
def need (a x : P) : ℤ := (r F L a : ℤ) + (o F L x : ℤ) - 6

/-- De paren (klasse, buitenpunt) waarover de census `need` evalueert. -/
def demand : Finset (P × P) :=
  (L ×ˢ (univ \ L)).filter (fun e => 0 < r F L e.1 ∧ ¬ covered F L e.1 e.2)

/-- census `pi`: buitenpunten met C1-vraag `need ≥ 1`. -/
def Pi : Finset P :=
  (univ \ L).filter (fun x => ∃ a ∈ L, (a, x) ∈ demand F L ∧ 1 ≤ need F L a x)

/-- census `kp`: kopiepunten, `need ≥ 2`. -/
def copyPts : Finset P :=
  (univ \ L).filter (fun x => ∃ a ∈ L, (a, x) ∈ demand F L ∧ 2 ≤ need F L a x)

/-- census `K`: kopievraag `∑ max(0, need − 1)`. -/
def K : ℤ := ∑ e ∈ demand F L, max 0 (need F L e.1 e.2 - 1)

/-- census `u = 6 − ncls`. -/
def u : ℕ := 6 - (L.filter (fun a => 0 < r F L a)).card

/-- census `np`: `∑_{x ∈ M∖L} (kap[x] − 1) + (ccnt[klasse van M] − 1)`. -/
def censusN' (M : Line) : ℕ :=
  ∑ x ∈ M \ L, (kap F L x - 1) + ∑ a ∈ M ∩ L, (r F L a - 1)

/-- Het driehoekstype bij `x₀` en `M` (census.c, regels "driehoekstype N'=9"). -/
def Triangle (x0 : P) (M : Line) : Prop :=
  M ∈ F ∧ (M \ L).card = 3 ∧ x0 ∉ M ∧
  (∀ y ∈ ((univ \ L) \ M).erase x0, ∀ z ∈ ((univ \ L) \ M).erase x0, y ≠ z →
    ∃ N ∈ Anc F L, N \ L = {y, z} ∧ ∀ a ∈ N ∩ L, a ∉ M) ∧
  censusN' F L M = 9

/-- De censuscategorie c9 (`cat[9]`, met het lijnbereik van `leaf`). -/
def C9 : Prop :=
  u F L = 0 ∧ 37 ≤ F.card ∧ F.card ≤ 54 ∧
    ∃ x0, Pi F L = {x0} ∧ kap F L x0 = 0 ∧ ∃ M, Triangle F L x0 M

/-- De censuscategorie c4 (`cat[4]`): K ≥ 3, één kopiepunt, met o = 6, en u = 0. -/
def C4 : Prop :=
  3 ≤ K F L ∧ ∃ x, copyPts F L = {x} ∧ o F L x = 6 ∧ u F L = 0

end Defs

variable {F : Finset Line} {L : Line}

/-! ## N′: de censusformule is `nPrime` -/

theorem censusN'_eq (g : Space F) {M : Line} (hM : M ∈ F) (h3 : (M \ L).card = 3) :
    censusN' F L M = EFL13C9Proj.nPrime F L M := by
  have hML : M ≠ L := by
    intro e; rw [e] at h3; simp at h3
  have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hM, Or.inr (by omega)⟩
  have hMnot : ¬ (M ∈ Out F L ∧ M.card = 2) := by
    rintro ⟨ho, hc⟩
    rw [out_sdiff ho] at h3
    omega
  let Sp : P → Finset Line := fun p => (Hp F L).filter
    (fun N => N ≠ L ∧ p ∈ N ∧ ¬ (N ∈ Out F L ∧ N.card = 2) ∧ N ≠ M)
  have hS : (Hp F L).filter (fun N => N ≠ L ∧ ¬ (N ∈ Out F L ∧ N.card = 2) ∧ Conf M N) =
      M.biUnion Sp := by
    ext N
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hN, ne, no2, hc⟩
      obtain ⟨neM, meet⟩ := (hc : M ≠ N ∧ ¬ Disjoint M N)
      obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 meet
      exact ⟨p, hpM, mem_filter.2 ⟨hN, ne, hpN, no2, fun e => neM e.symm⟩⟩
    · rintro ⟨p, hpM, hp⟩
      obtain ⟨hN, ne, hpN, no2, neM⟩ := mem_filter.1 hp
      exact ⟨hN, ne, no2, (⟨fun e => neM e.symm, not_disjoint_iff.2 ⟨p, hpM, hpN⟩⟩ :
        M ≠ N ∧ ¬ Disjoint M N)⟩
  have hdisj : (M : Set P).PairwiseDisjoint Sp := by
    intro p hp q hq pq
    rw [Function.onFun, disjoint_left]
    intro N hNp hNq
    obtain ⟨hN, -, hpN, -, neM⟩ := mem_filter.1 hNp
    obtain ⟨-, -, hqN, -, -⟩ := mem_filter.1 hNq
    exact neM (g.eq (mem_filter.1 hN).1 hM pq hpN hqN hp hq)
  have notM (p : P) : M ∉ Sp p := fun h => (mem_filter.1 h).2.2.2.2 rfl
  unfold EFL13C9Proj.nPrime censusN'
  rw [hS, card_biUnion hdisj, ← sum_sdiff (inter_subset_left : M ∩ L ⊆ M)]
  have e1 : M \ (M ∩ L) = M \ L := by
    ext x; simp only [mem_sdiff, mem_inter]; tauto
  rw [e1]
  congr 1
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hpM, hpL⟩ := mem_sdiff.1 hp
    have fib : (Hp F L).filter (fun N => N ≠ L ∧ p ∈ N ∧ ¬ (N ∈ Out F L ∧ N.card = 2)) =
        insert M (Sp p) := by
      ext N
      simp only [Sp, mem_filter, mem_insert]
      constructor
      · rintro ⟨hN, ne, hpN, no2⟩
        by_cases e : N = M
        · exact Or.inl e
        · exact Or.inr ⟨hN, ne, hpN, no2, e⟩
      · rintro (rfl | ⟨hN, ne, hpN, no2, -⟩)
        · exact ⟨hMHp, hML, hpM, hMnot⟩
        · exact ⟨hN, ne, hpN, no2⟩
    unfold kap
    rw [fib, card_insert_of_notMem (notM p)]
    simp
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hpM, hpL⟩ := mem_inter.1 hp
    have fib : thru (Anc F L) p = insert M (Sp p) := by
      ext N
      simp only [Sp, mem_thru, mem_filter, mem_insert]
      constructor
      · rintro ⟨hA, hpN⟩
        obtain ⟨hN, ne, meet, two⟩ := mem_filter.1 hA
        by_cases e : N = M
        · exact Or.inl e
        · refine Or.inr ⟨anc_subset_hp hA, ne, hpN, ?_, e⟩
          rintro ⟨ho, -⟩
          exact meet (mem_filter.1 ho).2
      · rintro (rfl | ⟨hN, ne, hpN, -, -⟩)
        · exact ⟨mem_filter.2 ⟨hM, hML, not_disjoint_iff.2 ⟨p, hpM, hpL⟩, by omega⟩, hpM⟩
        · obtain ⟨hNF, hor⟩ := mem_filter.1 hN
          refine ⟨mem_filter.2 ⟨hNF, ne, not_disjoint_iff.2 ⟨p, hpN, hpL⟩, ?_⟩, hpN⟩
          rcases hor with e | two
          · exact absurd e ne
          · exact two
    unfold r
    rw [fib, card_insert_of_notMem (notM p)]
    simp

/-! ## Afleiding van de velden van `C9Raw` -/

theorem exists_enum3 (s : Finset P) (h : s.card = 3) : ∃ T : Fin 3 ↪ P, univ.map T = s := by
  refine ⟨(s.orderEmbOfFin h).toEmbedding, ?_⟩
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨j, -, rfl⟩; exact s.orderEmbOfFin_mem h j
  · intro hx
    have hr : x ∈ Set.range (s.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨j, hj⟩ := hr
    exact ⟨j, mem_univ _, hj⟩

theorem erase_pair : ∀ i : Fin 3, ∃ i1 i2, i1 ≠ i2 ∧ univ.erase i = {i1, i2} := by decide

theorem kappa0_of {x0 : P} (hx0 : x0 ∉ L) (hk : kap F L x0 = 0) :
    ∀ N ∈ Hp F L, x0 ∈ N → N ∈ Out F L ∧ N.card = 2 := by
  intro N hN hx
  by_contra hc
  have hmem : N ∈ (Hp F L).filter (fun N => N ≠ L ∧ x0 ∈ N ∧ ¬ (N ∈ Out F L ∧ N.card = 2)) :=
    mem_filter.2 ⟨hN, fun e => hx0 (e ▸ hx), hx, hc⟩
  unfold kap at hk
  rw [card_eq_zero] at hk
  rw [hk] at hmem
  exact notMem_empty _ hmem

theorem used_of (h6 : L.card = 6) (hu : u F L = 0) : ∀ x ∈ L, ∃ N ∈ Anc F L, x ∈ N := by
  intro x hx
  have hfull : L.filter (fun a => 0 < r F L a) = L := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    unfold u at hu
    omega
  have hx' : x ∈ L.filter (fun a => 0 < r F L a) := by rw [hfull]; exact hx
  have hpos : 0 < r F L x := (mem_filter.1 hx').2
  unfold r at hpos
  obtain ⟨N, hN⟩ := card_pos.1 hpos
  exact ⟨N, (mem_thru.1 hN).1, (mem_thru.1 hN).2⟩

/-- Uit het driehoekstype bij `x₀ ∈ Π` volgen alle velden van `C9Raw`. -/
theorem exists_raw (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hu : u F L = 0)
    (hm : 37 ≤ F.card) {x0 : P} (hPi : x0 ∈ Pi F L) (hk : kap F L x0 = 0) {M : Line}
    (hT : Triangle F L x0 M) : Nonempty (C9Raw F L M) := by
  obtain ⟨hM, h3, hx0M, hpairs, h9⟩ := hT
  have hx0L : x0 ∉ L := (mem_sdiff.1 (mem_filter.1 hPi).1).2
  -- T: opsomming van M ∖ L
  obtain ⟨T, hTm⟩ := exists_enum3 (M \ L) h3
  have T_mem (j : Fin 3) : T j ∈ M \ L := by rw [← hTm]; simp
  -- W: opsomming van X ∖ (M ∪ {x₀})
  set Ws := ((univ \ L) \ M).erase x0 with hWs
  have cardX : (univ \ L).card = 7 := by
    rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, h6]
  have eqXM : (univ \ L) \ M = (univ \ L) \ (M \ L) := by
    ext z; simp only [mem_sdiff, mem_univ, true_and]; tauto
  have subML : M \ L ⊆ univ \ L := by
    intro z hz; simp only [mem_sdiff, mem_univ, true_and]; exact (mem_sdiff.1 hz).2
  have cardXM : ((univ \ L) \ M).card = 4 := by
    rw [eqXM, card_sdiff_of_subset subML, cardX, h3]
  have x0XM : x0 ∈ (univ \ L) \ M := by
    simp only [mem_sdiff, mem_univ, true_and]; exact ⟨hx0L, hx0M⟩
  have cardW : Ws.card = 3 := by rw [hWs, card_erase_of_mem x0XM, cardXM]
  obtain ⟨W, hWm⟩ := exists_enum3 Ws cardW
  have W_mem (i : Fin 3) : W i ∈ Ws := by rw [← hWm]; simp
  have W_ne (i : Fin 3) : W i ≠ x0 := (mem_erase.1 (W_mem i)).1
  have W_notL (i : Fin 3) : W i ∉ L := by
    have := (mem_erase.1 (W_mem i)).2
    simp only [mem_sdiff, mem_univ, true_and] at this
    exact this.1
  have W_notM (i : Fin 3) : W i ∉ M := by
    have := (mem_erase.1 (W_mem i)).2
    simp only [mem_sdiff, mem_univ, true_and] at this
    exact this.2
  have outside : ∀ z, z ∉ L ↔ (z = x0 ∨ (∃ i, z = W i) ∨ ∃ j, z = T j) := by
    intro z
    constructor
    · intro hz
      by_cases e : z = x0
      · exact Or.inl e
      by_cases hzM : z ∈ M
      · have hz' : z ∈ univ.map T := by rw [hTm]; exact mem_sdiff.2 ⟨hzM, hz⟩
        obtain ⟨j, -, hj⟩ := mem_map.1 hz'
        exact Or.inr (Or.inr ⟨j, hj.symm⟩)
      · have hz' : z ∈ univ.map W := by
          rw [hWm, hWs]
          exact mem_erase.2 ⟨e, by simp only [mem_sdiff, mem_univ, true_and]; exact ⟨hz, hzM⟩⟩
        obtain ⟨i, -, hi⟩ := mem_map.1 hz'
        exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hx0L
      · exact W_notL i
      · exact (mem_sdiff.1 (T_mem j)).2
  -- de W-paarlijnen
  have wl_ex (i : Fin 3) : ∃ N ∈ Anc F L, N \ L = (univ.erase i).map W ∧ ∀ a ∈ N ∩ L, a ∉ M := by
    obtain ⟨i1, i2, ne, he⟩ := erase_pair i
    obtain ⟨N, hN, hproj, hcl⟩ := hpairs (W i1) (W_mem i1) (W i2) (W_mem i2)
      (fun e => ne (W.injective e))
    refine ⟨N, hN, ?_, hcl⟩
    rw [hproj, he, map_insert, map_singleton]
  choose Wl wlAnc wlProj wlCl using wl_ex
  exact ⟨{
    g := g
    hL := hL
    hM := hM
    card6 := h6
    x0 := x0
    W := W
    T := T
    outside := outside
    x0W := fun i e => W_ne i e.symm
    x0T := fun j e => hx0M (e ▸ (mem_sdiff.1 (T_mem j)).1)
    apart := fun i j e => W_notM i (e ▸ (mem_sdiff.1 (T_mem j)).1)
    hMT := hTm.symm
    kappa0 := kappa0_of hx0L hk
    Wl := Wl
    wlAnc := wlAnc
    wlProj := wlProj
    wlClass := fun i a haL ha => wlCl i a (mem_inter.2 ⟨ha, haL⟩)
    nine := (censusN'_eq g hM h3) ▸ h9
    big := hm
    used := used_of h6 hu }⟩

/-! ## De kleurstelling op de oorspronkelijke geometrie -/

/-- **Stelling.** Elke lineaire ruimte op dertien punten met een 6-lijn `L` die in de
censuscategorie c9 valt, is te kleuren met dertien kleuren. -/
theorem c9_census_colorable (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hc : C9 F L) :
    EFL13Completion.Colorable F := by
  obtain ⟨hu, hm, -, x0, hPi, hk, M, hT⟩ := hc
  have hx0 : x0 ∈ Pi F L := by rw [hPi]; exact mem_singleton_self x0
  obtain ⟨raw⟩ := exists_raw g hL h6 hu hm hx0 hk hT
  exact c9_colorable_raw raw


end EFL13C9Census
