module
public import EFL13.LLGreedy
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# c9: de negen verankerde W×T-paren en de onverankerde T-lijn

Claude Opus 5.5, 6 december 2026. Privé.

Onder de oorspronkelijke hypothesen van het driehoekstype (zie
`claude-rang6-lokaal/catalogus/BEWIJS.md` §0) leidt `nine_anchored_and_T_free` af:

* elk van de negen paren `{W i, T j}` is de buitenprojectie van een verankerde lijn (uit `N′(M) = 9`);
* de lijn `M` met buitenprojectie `T` is onverankerd (uit `37 ≤ |F|`).

`N′(M)` is letterlijk `((phaseBase F L).filter (Conf M)).card` uit `LLLocalBudget`, met
`phaseBase F L = ph1 F L {L}`: de lijnen van `Hp F L` ongelijk aan `L` die geen buiten-2-lijn zijn.
-/

namespace EFL13C9Proj
open Finset LL

/-- `N′(M)`: buren van `M` in `Hp F L` buiten `L` die geen buiten-2-lijn zijn. -/
def nPrime (F : Finset Line) (L M : Line) : ℕ :=
  ((Hp F L).filter (fun N => N ≠ L ∧ ¬ (N ∈ Out F L ∧ N.card = 2) ∧ Conf M N)).card

variable {F : Finset Line} {L M : Line}

/-- Twee lijnen met twee gemeenschappelijke punten zijn gelijk. -/
theorem same_line (g : Space F) {N N' : Line} (hN : N ∈ F) (hN' : N' ∈ F) {p q : P} (pq : p ≠ q)
    (pN : p ∈ N) (qN : q ∈ N) (pN' : p ∈ N') (qN' : q ∈ N') : N = N' :=
  g.eq hN hN' pq pN qN pN' qN'

/-- Een lijn ongelijk aan `L` met minstens drie punten heeft twee verschillende buitenpunten. -/
theorem two_outside {N : Line} (h : 2 ≤ (N \ L).card) : ∃ y z, y ∈ N ∧ y ∉ L ∧ z ∈ N ∧ z ∉ L ∧ y ≠ z := by
  obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 (by omega : 1 < (N \ L).card)
  exact ⟨y, z, (mem_sdiff.1 hy).1, (mem_sdiff.1 hy).2, (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2, yz⟩

/-- In een lijn ongelijk aan `L`: |N| = |N \ L| + |N ∩ L| en |N ∩ L| ≤ 1. -/
theorem card_split (g : Space F) (hL : L ∈ F) {N : Line} (hN : N ∈ F) (ne : N ≠ L) :
    N.card = (N \ L).card + (N ∩ L).card ∧ (N ∩ L).card ≤ 1 :=
  ⟨(card_sdiff_add_card_inter N L).symm, meet_le g hL hN ne⟩

/-- Telling van paren: `∑ N ∈ F, C(|N|, 2) = C(13, 2) = 78`. -/
theorem pair_sum (g : Space F) : ∑ N ∈ F, N.card.choose 2 = 78 := by
  classical
  have disj : ∀ N ∈ F, ∀ N' ∈ F, N ≠ N' →
      Disjoint (powersetCard 2 N) (powersetCard 2 N') := by
    intro N hN N' hN' ne
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨sN, s2⟩ := mem_powersetCard.1 hs
    obtain ⟨sN', -⟩ := mem_powersetCard.1 hs'
    have := card_le_card (subset_inter sN sN')
    have := g.linear N hN N' hN' ne
    omega
  have cover : F.biUnion (powersetCard 2) = powersetCard 2 (univ : Finset P) := by
    ext s
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨N, -, -, h⟩; exact h
    · intro h
      obtain ⟨x, y, xy, rfl⟩ := card_eq_two.1 h
      obtain ⟨N, hN, xN, yN⟩ := g.complete x y xy
      have sub : ({x, y} : Finset P) ⊆ N := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact xN
        · rw [mem_singleton.1 hz]; exact yN
      exact ⟨N, hN, sub, h⟩
  have := card_biUnion disj
  rw [cover, card_powersetCard, card_univ, Fintype.card_fin] at this
  simp only [card_powersetCard] at this
  rw [← this]; rfl

/-- **Brug.** De oorspronkelijke c9-hypothesen geven de negen verankerde `W × T`-lijnen en een
onverankerde `T`-lijn. -/
theorem nine_anchored_and_T_free (g : Space F) (hL : L ∈ F) (hM : M ∈ F)
    (x0 : P) (W T : Fin 3 ↪ P)
    -- de zeven buitenpunten
    (outside : ∀ z, z ∉ L ↔ (z = x0 ∨ (∃ i, z = W i) ∨ ∃ j, z = T j))
    (x0W : ∀ i, x0 ≠ W i) (x0T : ∀ j, x0 ≠ T j) (apart : ∀ i j, W i ≠ T j)
    -- M heeft buitenprojectie T
    (hMT : M \ L = univ.map T)
    -- kappa(x0) = 0: door x0 lopen in Hp alleen buiten-2-lijnen
    (kappa0 : ∀ N ∈ Hp F L, x0 ∈ N → N ∈ Out F L ∧ N.card = 2)
    -- de drie W-paren: verankerd, projectie W \ {W i}, ander anker dan M
    (Wl : Fin 3 → Line) (wlAnc : ∀ i, Wl i ∈ Anc F L)
    (wlProj : ∀ i, Wl i \ L = (univ.erase i).map W)
    (wlClass : ∀ i, ∀ a ∈ L, a ∈ Wl i → a ∉ M)
    -- N′(M) = 9 en m ≥ 37
    (nine : nPrime F L M = 9) (big : 37 ≤ F.card) :
    (∀ i j, ∃ N ∈ Anc F L, N \ L = {W i, T j}) ∧ Disjoint M L := by
  classical
  -- elementaire feiten over de buitenpunten
  have wOut : ∀ i, W i ∉ L := fun i => (outside _).2 (Or.inr (Or.inl ⟨i, rfl⟩))
  have tOut : ∀ j, T j ∉ L := fun j => (outside _).2 (Or.inr (Or.inr ⟨j, rfl⟩))
  have x0Out : x0 ∉ L := (outside _).2 (Or.inl rfl)
  have tM : ∀ j, T j ∈ M := fun j => (mem_sdiff.1 (show T j ∈ M \ L by rw [hMT]; simp)).1
  have mOutT : ∀ z ∈ M, z ∉ L → ∃ j, z = T j := by
    intro z hz zL
    have : z ∈ M \ L := mem_sdiff.2 ⟨hz, zL⟩
    rw [hMT] at this
    obtain ⟨j, -, rfl⟩ := mem_map.1 this
    exact ⟨j, rfl⟩
  have wNotM : ∀ i, W i ∉ M := by
    intro i h
    obtain ⟨j, hj⟩ := mOutT _ h (wOut i)
    exact apart i j hj
  have x0NotM : x0 ∉ M := by
    intro h; obtain ⟨j, hj⟩ := mOutT _ h x0Out; exact x0T j hj
  have mNeL : M ≠ L := fun e => tOut 0 (e ▸ tM 0)
  have wlF : ∀ i, Wl i ∈ F := fun i => (mem_filter.1 (wlAnc i)).1
  have wlNeL : ∀ i, Wl i ≠ L := fun i => (mem_filter.1 (wlAnc i)).2.1
  have wlMem : ∀ i k, k ≠ i → W k ∈ Wl i := by
    intro i k hk
    exact (mem_sdiff.1 (show W k ∈ Wl i \ L by rw [wlProj]; simp [hk])).1
  have wlOut : ∀ i z, z ∈ Wl i → z ∉ L → ∃ k, k ≠ i ∧ z = W k := by
    intro i z hz zL
    have : z ∈ Wl i \ L := mem_sdiff.2 ⟨hz, zL⟩
    rw [wlProj] at this
    obtain ⟨k, hk, rfl⟩ := mem_map.1 this
    exact ⟨k, ne_of_mem_erase hk, rfl⟩
  -- twee verschillende W-punten liggen op een W-lijn
  have wPairLine : ∀ k k', k ≠ k' → ∃ i, W k ∈ Wl i ∧ W k' ∈ Wl i := by
    intro k k' kk
    have : ∃ i, i ≠ k ∧ i ≠ k' := by
      have c : (((univ : Finset (Fin 3)).erase k).erase k').card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm kk, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
      obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (((univ : Finset (Fin 3)).erase k).erase k').card)
      exact ⟨i, ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩
    obtain ⟨i, ik, ik'⟩ := this
    exact ⟨i, wlMem i k (Ne.symm ik), wlMem i k' (Ne.symm ik')⟩
  -- de unieke lijn door W i en T j
  have exWT : ∀ i j, ∃ N ∈ F, W i ∈ N ∧ T j ∈ N := fun i j => g.complete _ _ (apart i j)
  choose WT hWTF hWTw hWTt using exWT
  have wtNeL : ∀ i j, WT i j ≠ L := fun i j e => wOut i (e ▸ hWTw i j)
  -- buitenpunten van een lijn door W i en T j: alleen W i en T j
  have wtOutside : ∀ i j z, z ∈ WT i j → z ∉ L → z = W i ∨ z = T j := by
    intro i j z hz zL
    rcases (outside z).1 zL with ex | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · rw [ex] at hz
      -- x0 op de lijn: dan is die lijn een buiten-2-lijn, maar ze bevat drie punten
      have hp : WT i j ∈ Hp F L := mem_filter.2 ⟨hWTF i j, Or.inr (by
        have : ({W i, T j} : Finset P) ⊆ WT i j \ L := by
          intro y hy; rcases mem_insert.1 hy with rfl | hy
          · exact mem_sdiff.2 ⟨hWTw i j, wOut i⟩
          · rw [mem_singleton.1 hy]; exact mem_sdiff.2 ⟨hWTt i j, tOut j⟩
        have := card_le_card this; rw [card_pair (apart i j)] at this; exact this)⟩
      obtain ⟨-, c2⟩ := kappa0 _ hp hz
      have : ({x0, W i, T j} : Finset P) ⊆ WT i j := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hz
        · exact hWTw i j
        · exact hWTt i j
      have := card_le_card this
      have nx : x0 ∉ ({W i, T j} : Finset P) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨x0W i, x0T j⟩
      rw [card_insert_of_notMem nx, card_pair (apart i j)] at this
      omega
    · by_cases ki : k = i
      · exact Or.inl (by rw [ki])
      · obtain ⟨l, hl1, hl2⟩ := wPairLine k i ki
        have eq := same_line g (hWTF i j) (wlF l) (show W k ≠ W i from fun e => ki (W.injective e))
          hz (hWTw i j) hl1 hl2
        exfalso
        have ht : T j ∈ Wl l := eq ▸ hWTt i j
        obtain ⟨m, -, hm⟩ := wlOut l _ ht (tOut j)
        exact apart m j hm.symm
    · by_cases lj : l = j
      · exact Or.inr (by rw [lj])
      · have eq := same_line g (hWTF i j) hM (fun e => lj (T.injective e))
          hz (hWTt i j) (tM l) (tM j)
        exact absurd (eq ▸ hWTw i j) (wNotM i)
  have wtProj : ∀ i j, WT i j \ L = {W i, T j} := by
    intro i j; ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, zL⟩; exact wtOutside i j z hz zL
    · rintro (rfl | rfl)
      · exact ⟨hWTw i j, wOut i⟩
      · exact ⟨hWTt i j, tOut j⟩
  have wtHp : ∀ i j, WT i j ∈ Hp F L := fun i j =>
    mem_filter.2 ⟨hWTF i j, Or.inr (by rw [wtProj, card_pair (apart i j)])⟩
  -- (a) de N′-verzameling ligt in het beeld van WT
  set S := (Hp F L).filter (fun N => N ≠ L ∧ ¬ (N ∈ Out F L ∧ N.card = 2) ∧ Conf M N) with hS
  have sub : S ⊆ (univ : Finset (Fin 3 × Fin 3)).image (fun ij => WT ij.1 ij.2) := by
    intro N hN
    obtain ⟨hNHp, nL, notO2, ⟨mN, meet⟩⟩ := mem_filter.1 hN
    have hNF : N ∈ F := (mem_filter.1 hNHp).1
    have big2 : 2 ≤ (N \ L).card := by
      rcases (mem_filter.1 hNHp).2 with e | h
      · exact absurd e nL
      · exact h
    obtain ⟨p, pM, pN⟩ := not_disjoint_iff.1 meet
    simp only [mem_image, mem_univ, true_and, Prod.exists]
    by_cases pL : p ∈ L
    · -- gedeeld anker: onmogelijk
      exfalso
      obtain ⟨y, z, yN, yL, zN, zL, yz⟩ := two_outside big2
      have noX : ∀ v ∈ N, v ∉ L → v ≠ x0 := by
        intro v vN vL e
        have := (kappa0 N hNHp (e ▸ vN)).1
        exact disjoint_left.1 (mem_filter.1 this).2 pN pL
      have noT : ∀ v ∈ N, v ∉ L → ∀ j, v ≠ T j := by
        intro v vN vL j e
        have pT : p ≠ T j := fun h => tOut j (by rw [← h]; exact pL)
        have eq := same_line g hNF hM pT pN (e ▸ vN) pM (tM j)
        exact mN eq.symm
      have isW : ∀ v ∈ N, v ∉ L → ∃ k, v = W k := by
        intro v vN vL
        rcases (outside v).1 vL with e | h | ⟨j, e⟩
        · exact absurd e (noX v vN vL)
        · exact h
        · exact absurd e (noT v vN vL j)
      obtain ⟨k, rfl⟩ := isW y yN yL
      obtain ⟨k', rfl⟩ := isW z zN zL
      have kk : k ≠ k' := fun e => yz (by rw [e])
      obtain ⟨i, hi, hi'⟩ := wPairLine k k' kk
      have eq := same_line g hNF (wlF i) yz yN zN hi hi'
      exact wlClass i p pL (eq ▸ pN) pM
    · obtain ⟨j, rfl⟩ := mOutT p pM pL
      obtain ⟨y, z, yN, yL, zN, zL, yz⟩ := two_outside big2
      -- een tweede buitenpunt naast T j
      have other : ∃ v ∈ N, v ∉ L ∧ v ≠ T j := by
        by_cases e : y = T j
        · exact ⟨z, zN, zL, fun h => yz (e.trans h.symm)⟩
        · exact ⟨y, yN, yL, e⟩
      obtain ⟨v, vN, vL, vT⟩ := other
      rcases (outside v).1 vL with rfl | ⟨i, rfl⟩ | ⟨l, rfl⟩
      · exact absurd (kappa0 N hNHp vN) notO2
      · refine ⟨i, j, ?_⟩
        exact same_line g (hWTF i j) hNF (apart i j) (hWTw i j) (hWTt i j) vN pN
      · have eq := same_line g hNF hM vT vN pN (tM l) (tM j)
        exact absurd eq.symm mN
  have nineS : S.card = 9 := nine
  have imgle : ((univ : Finset (Fin 3 × Fin 3)).image (fun ij => WT ij.1 ij.2)).card ≤ 9 := by
    have := card_image_le (s := (univ : Finset (Fin 3 × Fin 3))) (f := fun ij => WT ij.1 ij.2)
    simpa using this
  have Seq : S = (univ : Finset (Fin 3 × Fin 3)).image (fun ij => WT ij.1 ij.2) :=
    eq_of_subset_of_card_le sub (by omega)
  have wtInS : ∀ i j, WT i j ∈ S := fun i j => by rw [Seq]; exact mem_image.2 ⟨(i, j), mem_univ _, rfl⟩
  have wtAnc : ∀ i j, WT i j ∈ Anc F L := by
    intro i j
    obtain ⟨-, -, notO2, -⟩ := mem_filter.1 (wtInS i j)
    refine mem_filter.2 ⟨hWTF i j, wtNeL i j, ?_, by rw [wtProj, card_pair (apart i j)]⟩
    intro d
    apply notO2
    refine ⟨mem_filter.2 ⟨hWTF i j, d⟩, ?_⟩
    rw [← sdiff_eq_self_of_disjoint d, wtProj, card_pair (apart i j)]
  refine ⟨fun i j => ⟨WT i j, wtAnc i j, wtProj i j⟩, ?_⟩
  -- (b) telling: |F| = 41 - C(|M|, 2)
  have card3 : ∀ N ∈ Anc F L, (N \ L).card = 2 → N.card = 3 := by
    intro N hN h2
    obtain ⟨hNF, nL, meet, -⟩ := mem_filter.1 hN
    obtain ⟨split, le1⟩ := card_split g hL hNF nL
    have : 1 ≤ (N ∩ L).card := card_pos.2 (by
      obtain ⟨p, h1, h2⟩ := not_disjoint_iff.1 meet; exact ⟨p, mem_inter.2 ⟨h1, h2⟩⟩)
    omega
  have wlCard : ∀ i, (Wl i).card = 3 := fun i => card3 _ (wlAnc i) (by
    rw [wlProj, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have wtCard : ∀ i j, (WT i j).card = 3 := fun i j =>
    card3 _ (wtAnc i j) (by rw [wtProj, card_pair (apart i j)])
  have lCard : L.card = 6 := by
    have h7 : (univ \ L).card = 7 := by
      have e : univ \ L = insert x0 (univ.map W ∪ univ.map T) := by
        ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_map]
        rw [outside z]; simp [eq_comm]
      rw [e, card_insert_of_notMem (by simp [mem_union, mem_map]; exact ⟨fun i e => x0W i e.symm, fun j e => x0T j e.symm⟩),
        card_union_of_disjoint (disjoint_left.2 (by
          intro z hz hz'; obtain ⟨i, -, rfl⟩ := mem_map.1 hz; obtain ⟨j, -, e⟩ := mem_map.1 hz'
          exact apart i j e.symm)), card_map, card_map, card_univ, Fintype.card_fin]
    have := card_sdiff_add_card_inter (univ : Finset P) L
    rw [h7, univ_inter, card_univ, Fintype.card_fin] at this
    omega
  -- bijzondere lijnen
  set Wset := (univ : Finset (Fin 3)).image Wl with hWset
  set WTset := (univ : Finset (Fin 3 × Fin 3)).image (fun ij => WT ij.1 ij.2) with hWTset
  have wlInj : Function.Injective Wl := by
    intro i i' e
    by_contra ne
    -- W i ligt op Wl i' maar niet op Wl i
    have h1 : W i ∈ Wl i' := wlMem i' i ne
    have h2 : W i ∉ Wl i \ L := by rw [wlProj]; simp
    exact h2 (mem_sdiff.2 ⟨e ▸ h1, wOut i⟩)
  have wtInj : Function.Injective (fun ij : Fin 3 × Fin 3 => WT ij.1 ij.2) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    simp only at e
    have h := congrArg (fun N => N \ L) e
    simp only [wtProj] at h
    have hi : W i ∈ ({W i', T j'} : Finset P) := h ▸ (by simp)
    have hj : T j ∈ ({W i', T j'} : Finset P) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact absurd hj.symm (apart i' j)
      · rw [W.injective hi, T.injective hj]
    · exact absurd hi (apart i j')
  have wCard : Wset.card = 3 := by
    rw [hWset, card_image_of_injective _ wlInj, card_univ, Fintype.card_fin]
  have wtCardS : WTset.card = 9 := by
    rw [hWTset, card_image_of_injective _ wtInj, card_univ, Fintype.card_prod, Fintype.card_fin]
  have dWWT : Disjoint Wset WTset := by
    rw [disjoint_left]; intro N h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1; obtain ⟨⟨i', j⟩, -, e⟩ := mem_image.1 h2
    simp only at e
    obtain ⟨m, -, hm⟩ := wlOut i (T j) (e ▸ hWTt i' j) (tOut j)
    exact apart m j hm.symm
  have mNotW : M ∉ Wset := by
    intro h; obtain ⟨i, -, e⟩ := mem_image.1 h
    obtain ⟨m, -, hm⟩ := wlOut i (T 0) (e ▸ tM 0) (tOut 0); exact apart m 0 hm.symm
  have mNotWT : M ∉ WTset := by
    intro h; obtain ⟨⟨i, j⟩, -, e⟩ := mem_image.1 h; simp only at e
    exact wNotM i (e ▸ hWTw i j)
  have lNotW : L ∉ Wset := by
    intro h; obtain ⟨i, -, e⟩ := mem_image.1 h; exact wlNeL i e
  have lNotWT : L ∉ WTset := by
    intro h; obtain ⟨⟨i, j⟩, -, e⟩ := mem_image.1 h; exact wtNeL i j e
  set Spec := insert L (insert M (Wset ∪ WTset)) with hSpec
  have specCard : Spec.card = 14 := by
    rw [hSpec, card_insert_of_notMem (by simp [mem_union, lNotW, lNotWT, Ne.symm mNeL]),
      card_insert_of_notMem (by simp [mem_union, mNotW, mNotWT]), card_union_of_disjoint dWWT, wCard, wtCardS]
  have specSub : Spec ⊆ F := by
    intro N hN
    simp only [hSpec, mem_insert, mem_union] at hN
    rcases hN with rfl | rfl | h | h
    · exact hL
    · exact hM
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h; exact wlF i
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.1 h; exact hWTF i j
  -- elke andere lijn heeft precies twee punten
  have rest2 : ∀ N ∈ F \ Spec, N.card = 2 := by
    intro N hN
    obtain ⟨hNF, nS⟩ := mem_sdiff.1 hN
    simp only [hSpec, mem_insert, mem_union, not_or] at nS
    obtain ⟨nL, nM, nW, nWT⟩ := nS
    obtain ⟨split, le1⟩ := card_split g hL hNF nL
    have sz := g.size N hNF
    by_contra c
    have big2 : 2 ≤ (N \ L).card := by omega
    have hp : N ∈ Hp F L := mem_filter.2 ⟨hNF, Or.inr big2⟩
    obtain ⟨y, z, yN, yL, zN, zL, yz⟩ := two_outside big2
    have noX : ∀ v ∈ N, v ∉ L → v ≠ x0 := fun v vN vL e => c (kappa0 N hp (e ▸ vN)).2
    rcases (outside y).1 yL with e | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · exact noX y yN yL e
    · rcases (outside z).1 zL with e | ⟨k', rfl⟩ | ⟨l', rfl⟩
      · exact noX z zN zL e
      · obtain ⟨i, hi, hi'⟩ := wPairLine k k' (fun e => yz (by rw [e]))
        exact nW (mem_image.2 ⟨i, mem_univ _, (same_line g hNF (wlF i) yz yN zN hi hi').symm⟩)
      · exact nWT (mem_image.2 ⟨(k, l'), mem_univ _,
          (same_line g hNF (hWTF k l') (apart k l') yN zN (hWTw k l') (hWTt k l')).symm⟩)
    · rcases (outside z).1 zL with e | ⟨k', rfl⟩ | ⟨l', rfl⟩
      · exact noX z zN zL e
      · exact nWT (mem_image.2 ⟨(k', l), mem_univ _,
          (same_line g hNF (hWTF k' l) (Ne.symm (apart k' l)) yN zN (hWTt k' l) (hWTw k' l)).symm⟩)
      · exact nM (same_line g hNF hM yz yN zN (tM l) (tM l'))
  -- som over F = som over Spec + |F \ Spec|
  have sumF := pair_sum g
  rw [← sdiff_union_of_subset specSub, sum_union sdiff_disjoint] at sumF
  have sumRest : ∑ N ∈ F \ Spec, N.card.choose 2 = (F \ Spec).card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl (fun N hN => by rw [rest2 N hN]; rfl)
  have sumSpec : ∑ N ∈ Spec, N.card.choose 2 = 15 + M.card.choose 2 + 9 + 27 := by
    rw [hSpec, sum_insert (by simp [mem_union, lNotW, lNotWT, Ne.symm mNeL]),
      sum_insert (by simp [mem_union, mNotW, mNotWT]), sum_union dWWT, hWset, hWTset,
      sum_image (fun a _ b _ e => wlInj e), sum_image (fun a _ b _ e => wtInj e), lCard]
    have c62 : Nat.choose 6 2 = 15 := by decide
    simp [wlCard, wtCard, c62]
    omega
  rw [sumRest, sumSpec] at sumF
  have cardF : F.card = Spec.card + (F \ Spec).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset specSub]
  -- M heeft drie buitenpunten en hoogstens één ankerpunt
  obtain ⟨splitM, leM⟩ := card_split g hL hM mNeL
  have mOutCard : (M \ L).card = 3 := by rw [hMT, card_map, card_univ, Fintype.card_fin]
  have m3 : M.card = 3 := by
    by_contra c
    have m4 : M.card = 4 := by omega
    have c4 : M.card.choose 2 = 6 := by rw [m4]; decide
    omega
  have z : (M ∩ L).card = 0 := by omega
  rw [disjoint_left]
  intro a aM aL
  have : a ∈ M ∩ L := mem_inter.2 ⟨aM, aL⟩
  rw [card_eq_zero.1 z] at this
  exact notMem_empty a this

end EFL13C9Proj

