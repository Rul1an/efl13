module
public import EFL13.SixQuad.Cellen
public import EFL13.SixQuad.NFBasis
@[expose] public section

/-!
# Normaalvorm voor één vijf en twee quads: algemene stappen

Bruikbaar voor elke q: de vijf en de eerste twee quads (het paar met het kleinste geval) worden met
een puntpermutatie op een vaste vertegenwoordiger van hun geval gebracht.
-/

namespace EFLLeeg15
open Finset

/-! ## Permutatie uit de zeven getallen -/

theorem perm_of_numbers {A B C A' B' C' : Line}
    (hA : A.card = A'.card) (hB : B.card = B'.card) (hC : C.card = C'.card)
    (hAB : (A ∩ B).card = (A' ∩ B').card) (hAC : (A ∩ C).card = (A' ∩ C').card)
    (hBC : (B ∩ C).card = (B' ∩ C').card) (hABC : (A ∩ B ∩ C).card = (A' ∩ B' ∩ C').card) :
    ∃ σ : Equiv.Perm P, A.map σ.toEmbedding = A' ∧ B.map σ.toEmbedding = B' ∧
      C.map σ.toEmbedding = C' := by
  apply perm_of_celCard
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := cel_vergelijkingen A B C
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := cel_vergelijkingen A' B' C'
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> omega

/-! ## Het geval onder permutaties en verwisseling -/

theorem inter_lineEmb (σ : Equiv.Perm P) (A B : Line) :
    lineEmb σ A ∩ lineEmb σ B = lineEmb σ (A ∩ B) := by
  simp only [lineEmb_apply]; exact (map_inter A B).symm

theorem geval_map (σ : Equiv.Perm P) (F A B : Line) :
    geval (lineEmb σ F) (lineEmb σ A) (lineEmb σ B) = geval F A B := by
  unfold geval
  rw [inter_lineEmb, inter_lineEmb, inter_lineEmb, card_lineEmb, card_lineEmb, card_lineEmb]
  congr 2
  simp only [lineEmb_apply, map_subset_map]

theorem geval_symm (F A B : Line) : geval F A B = geval F B A := by
  unfold geval
  rw [max_comm, min_comm, inter_comm A B]

/-- De doorsnede van drie lijnen bij een snijpunt van hoogstens één punt. -/
theorem card_inter3 {F A B : Line} (h : (A ∩ B).card ≤ 1) :
    (F ∩ A ∩ B).card = if (A ∩ B).card = 1 ∧ A ∩ B ⊆ F then 1 else 0 := by
  have hsub : F ∩ A ∩ B ⊆ A ∩ B := by intro x hx; simp only [mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
  split_ifs with hc
  · have : F ∩ A ∩ B = A ∩ B := by
      apply subset_antisymm hsub
      intro x hx
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hc.2 hx, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
    rw [this, hc.1]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    apply hc
    have hxab : x ∈ A ∩ B := hsub hx
    have h1 : (A ∩ B).card = 1 := by
      have := card_pos.mpr ⟨x, hxab⟩; omega
    refine ⟨h1, ?_⟩
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    intro z hz
    rw [hy, mem_singleton] at hz hxab
    rw [hz, ← hxab]
    exact (mem_inter.mp (mem_inter.mp hx).1).1

/-- Het doorsnedepatroon dat bij een geval hoort: `(|A∩F|, |B∩F|, |A∩B|, |F∩A∩B|)`. -/
def patOf : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0) | 1 => (0, 0, 1, 0) | 2 => (1, 0, 0, 0) | 3 => (1, 0, 1, 0)
  | 4 => (1, 1, 0, 0) | 5 => (1, 1, 1, 0) | 6 => (1, 1, 1, 1) | _ => (0, 0, 0, 0)

/-- Uit het geval volgt het patroon, als `A` minstens zo veel van `F` raakt als `B`. -/
theorem pat_of_geval {F A B : Line} (hAF : (A ∩ F).card ≤ 1) (hBF : (B ∩ F).card ≤ 1)
    (hAB : (A ∩ B).card ≤ 1) (hor : (B ∩ F).card ≤ (A ∩ F).card) :
    geval F A B ≤ 6 ∧
    ((A ∩ F).card, (B ∩ F).card, (A ∩ B).card, (F ∩ A ∩ B).card) = patOf (geval F A B) := by
  rw [card_inter3 hAB]
  have hsubF : A ∩ B ⊆ F → (A ∩ B).card ≤ (B ∩ F).card := by
    intro h; apply card_le_card; intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2, h hx⟩
  have hsubF' : A ∩ B ⊆ F → (A ∩ B).card ≤ (A ∩ F).card := by
    intro h; apply card_le_card; intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, h hx⟩
  unfold geval caseKey
  rw [max_eq_left hor, min_eq_right hor]
  by_cases hon : (A ∩ B).card = 1 ∧ A ∩ B ⊆ F
  · have h1 := hsubF hon.2
    have h2 := hsubF' hon.2
    simp only [hon, decide_true, ↓reduceIte, and_self]
    interval_cases (A ∩ F).card <;> interval_cases (B ∩ F).card <;> simp_all [patOf]
  · simp only [hon, decide_false, ↓reduceIte]
    interval_cases (A ∩ F).card <;> interval_cases (B ∩ F).card <;> interval_cases (A ∩ B).card <;>
      simp_all [patOf]

/-! ## Van drie toelaatbare extra quads naar een getuige -/

theorem lineEmb_trans (σ τ : Equiv.Perm P) (L : Line) :
    lineEmb (τ.trans σ) L = lineEmb σ (lineEmb τ L) := by
  simp only [lineEmb_apply, map_map]; rfl

/-- Generieke stap voor een geval: uit de twee kernelcontroles en drie toelaatbare, paarsgewijs
lineaire extra quads volgt een vertegenwoordiger en een permutatie. -/
theorem stap (k : Nat) (bs : List Nat) (cands : List Line) (wits : List (Nat × List Nat))
    (hcand : ∀ t, condC k (ofMask (bs.getD 1 0)) (ofMask (bs.getD 2 0)) t = true → t ∈ cands)
    (hwit : allPairs (witOK bs) ((cands.sublistsLen 3).filter (compat k)) wits = true)
    (hnd : cands.Nodup) (T : Finset Line) (hT3 : T.card = 3)
    (hTc : ∀ t ∈ T, condC k (ofMask (bs.getD 1 0)) (ofMask (bs.getD 2 0)) t = true)
    (hTp : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1 ∧ k ≤ geval F0 t u) :
    ∃ r < 28, ∃ τ : Equiv.Perm P,
      (sk (reps.getD r [])).map (lineEmb τ) = (bs.map ofMask).toFinset ∪ T := by
  set l := cands.filter (fun t => decide (t ∈ T)) with hl
  have hsub : l.Sublist cands := List.filter_sublist
  have hlnd : l.Nodup := hnd.sublist hsub
  have hlT : l.toFinset = T := by
    ext t
    simp only [List.mem_toFinset, hl, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hcand t (hTc t h), h⟩⟩
  have hlen : l.length = 3 := by
    rw [← List.toFinset_card_of_nodup hlnd, hlT, hT3]
  have hmem : l ∈ (cands.sublistsLen 3).filter (compat k) := by
    rw [List.mem_filter]
    refine ⟨List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, ?_⟩
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp hlen
    have hin : ∀ x ∈ l, x ∈ T := fun x hx => by rw [← hlT]; exact List.mem_toFinset.mpr hx
    rw [habc] at hlnd hin
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hlnd
    have ha := hin a (by simp); have hb := hin b (by simp); have hc := hin c (by simp)
    rw [habc]
    simp only [compat, decide_eq_true_eq]
    obtain ⟨p1, q1⟩ := hTp a ha b hb hlnd.1.1
    obtain ⟨p2, q2⟩ := hTp a ha c hc hlnd.1.2
    obtain ⟨p3, q3⟩ := hTp b hb c hc hlnd.2
    exact ⟨p1, p2, p3, q1, q2, q3⟩
  obtain ⟨w, _, hok⟩ := allPairs_mem hwit l hmem
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hinj, himg⟩, hr⟩ := hok
  refine ⟨w.1, hr, Equiv.ofBijective (fl w.2) (Finite.injective_iff_bijective.mp hinj), ?_⟩
  rw [← hlT, ← himg, map_eq_image]
  congr 1
  funext L
  simp only [lineEmb_apply, map_eq_image]
  rfl

/-- Een vertegenwoordiger met index onder 28 zit in `reps`. -/
theorem getD_mem_reps {r : Nat} (hr : r < 28) : reps.getD r [] ∈ reps := by
  have hlen : reps.length = 28 := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

/-- Normalisatie in één geval `k`: uit een minimaal, geörienteerd paar quads `A, B` en de
kernelcontroles van geval `k` volgt dat het skelet een permutatie van een vertegenwoordiger is. -/
theorem stapNorm (k : Nat) (bs : List Nat) (cands : List Line) (wits : List (Nat × List Nat))
    (hcand : ∀ t, condC k (ofMask (bs.getD 1 0)) (ofMask (bs.getD 2 0)) t = true → t ∈ cands)
    (hwit : allPairs (witOK bs) ((cands.sublistsLen 3).filter (compat k)) wits = true)
    (hnd : cands.Nodup)
    (hbs : (bs.map ofMask).toFinset = {F0, ofMask (bs.getD 1 0), ofMask (bs.getD 2 0)})
    (hR : F0.card = 5 ∧ (ofMask (bs.getD 1 0)).card = 4 ∧ (ofMask (bs.getD 2 0)).card = 4 ∧
      (F0 ∩ ofMask (bs.getD 1 0)).card = (patOf k).1 ∧
      (F0 ∩ ofMask (bs.getD 2 0)).card = (patOf k).2.1 ∧
      (ofMask (bs.getD 1 0) ∩ ofMask (bs.getD 2 0)).card = (patOf k).2.2.1 ∧
      (F0 ∩ ofMask (bs.getD 1 0) ∩ ofMask (bs.getD 2 0)).card = (patOf k).2.2.2)
    {S : Finset Line} {F A B : Line} (hS : Skelet15 S)
    (hF : S.filter (fun L => L.card = 5) = {F})
    (hA : A ∈ S) (hA4 : A.card = 4) (hB : B ∈ S) (hB4 : B.card = 4) (hAB : A ≠ B)
    (hk : geval F A B = k) (hor : (B ∩ F).card ≤ (A ∩ F).card)
    (hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → k ≤ geval F X Y) :
    ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ) := by
  obtain ⟨hsz, hlin, h5, h4⟩ := hS
  have hFm : F ∈ S.filter (fun L => L.card = 5) := by rw [hF]; exact mem_singleton_self F
  rw [mem_filter] at hFm
  obtain ⟨hFS, hF5⟩ := hFm
  have neF : ∀ {X : Line}, X.card = 4 → X ≠ F := fun hX e => by rw [e, hF5] at hX; omega
  have hAF := hlin A hA F hFS (neF hA4)
  have hBF := hlin B hB F hFS (neF hB4)
  have hABc := hlin A hA B hB hAB
  obtain ⟨_, hpat⟩ := pat_of_geval hAF hBF hABc hor
  rw [hk] at hpat
  have p1 : (A ∩ F).card = (patOf k).1 := congrArg (·.1) hpat
  have p2 : (B ∩ F).card = (patOf k).2.1 := congrArg (·.2.1) hpat
  have p3 : (A ∩ B).card = (patOf k).2.2.1 := congrArg (·.2.2.1) hpat
  have p4 : (F ∩ A ∩ B).card = (patOf k).2.2.2 := congrArg (·.2.2.2) hpat
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := hR
  set R1 := ofMask (bs.getD 1 0)
  set R2 := ofMask (bs.getD 2 0)
  obtain ⟨σ, hσF, hσA, hσB⟩ := perm_of_numbers (A := F) (B := A) (C := B) (A' := F0) (B' := R1)
    (C' := R2) (by rw [hF5, r0]) (by rw [hA4, r1]) (by rw [hB4, r2])
    (by rw [inter_comm, p1, r3]) (by rw [inter_comm, p2, r4]) (by rw [p3, r5]) (by rw [p4, r6])
  have eF : lineEmb σ F = F0 := hσF
  have eA : lineEmb σ A = R1 := hσA
  have eB : lineEmb σ B = R2 := hσB
  set Qs := S.filter (fun L => L.card = 4) with hQs
  have hAQ : A ∈ Qs := mem_filter.mpr ⟨hA, hA4⟩
  have hBQ : B ∈ Qs := mem_filter.mpr ⟨hB, hB4⟩
  set T := (Qs \ {A, B}).map (lineEmb σ) with hT
  have hsubAB : ({A, B} : Finset Line) ⊆ Qs := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hT3 : T.card = 3 := by
    rw [hT, card_map, card_sdiff_of_subset hsubAB, h4, card_pair hAB]
  have memT : ∀ {t'}, t' ∈ T → ∃ t, t ∈ S ∧ t.card = 4 ∧ t ≠ A ∧ t ≠ B ∧ lineEmb σ t = t' := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := mem_map.mp ht'
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or, hQs, mem_filter] at ht
    exact ⟨t, ht.1.1, ht.1.2, ht.2.1, ht.2.2, rfl⟩
  have hTc : ∀ t ∈ T, condC k R1 R2 t = true := by
    intro t' ht'
    obtain ⟨t, htS, ht4, htA, htB, rfl⟩ := memT ht'
    simp only [condC, decide_eq_true_eq]
    refine ⟨by rw [card_lineEmb, ht4], ?_, ?_, ?_, ?_, ?_⟩
    · rw [← eF, inter_lineEmb, card_lineEmb]; exact hlin t htS F hFS (neF ht4)
    · rw [← eA, inter_lineEmb, card_lineEmb]; exact hlin t htS A hA htA
    · rw [← eB, inter_lineEmb, card_lineEmb]; exact hlin t htS B hB htB
    · rw [← eF, ← eA, geval_map]; exact hmin t htS A hA ht4 hA4 htA
    · rw [← eF, ← eB, geval_map]; exact hmin t htS B hB ht4 hB4 htB
  have hTp : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1 ∧ k ≤ geval F0 t u := by
    intro t' ht' u' hu' hne
    obtain ⟨t, htS, ht4, -, -, rfl⟩ := memT ht'
    obtain ⟨u, huS, hu4, -, -, rfl⟩ := memT hu'
    have htu : t ≠ u := fun e => hne (by rw [e])
    refine ⟨by rw [inter_lineEmb, card_lineEmb]; exact hlin t htS u huS htu, ?_⟩
    rw [← eF, geval_map]; exact hmin t htS u huS ht4 hu4 htu
  obtain ⟨r, hr, τ, hτ⟩ := stap k bs cands wits hcand hwit hnd T hT3 hTc hTp
  -- het skelet na sigma
  have hSdec : S = insert F (insert A (insert B (Qs \ {A, B}))) := by
    ext L
    simp only [mem_insert, mem_sdiff, mem_singleton, hQs, mem_filter, not_or]
    constructor
    · intro hL
      rcases hsz L hL with h | h
      · by_cases e1 : L = A
        · exact Or.inr (Or.inl e1)
        by_cases e2 : L = B
        · exact Or.inr (Or.inr (Or.inl e2))
        exact Or.inr (Or.inr (Or.inr ⟨⟨hL, h⟩, e1, e2⟩))
      · left
        have : L ∈ S.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hL, h⟩
        rw [hF] at this; exact mem_singleton.mp this
    · rintro (rfl | rfl | rfl | ⟨⟨h, _⟩, _⟩) <;> assumption
  have hSmap : S.map (lineEmb σ) = (bs.map ofMask).toFinset ∪ T := by
    rw [hbs, hSdec, map_insert, map_insert, map_insert, eF, eA, eB, ← hT]
    ext L; simp only [mem_insert, mem_union, mem_singleton]; tauto
  refine ⟨τ.trans σ.symm, reps.getD r [], getD_mem_reps hr, ?_⟩
  have e1 : (sk (reps.getD r [])).map (lineEmb (τ.trans σ.symm)) =
      ((sk (reps.getD r [])).map (lineEmb τ)).map (lineEmb σ.symm) := by
    rw [map_map]
    congr 1
    ext L : 1
    exact lineEmb_trans σ.symm τ L
  rw [e1, hτ, ← hSmap, map_lineEmb_symm]

end EFLLeeg15
