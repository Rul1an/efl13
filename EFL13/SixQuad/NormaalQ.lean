module
public import EFL13.SixQuad.Normaal15
public import EFL13.SkStar
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15

def Skelet6 (S : Finset Line) : Prop :=
  (∀ L ∈ S, L.card = 4 ∨ L.card = 5) ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) ∧
  (S.filter (fun L => L.card = 5)).card = 1 ∧
  (S.filter (fun L => L.card = 4)).card = 6

def base : Nat → List Nat
  | 0 => [31,480,7680]
  | 1 => [31,480,3616]
  | 2 => [31,225,3840]
  | 3 => [31,225,1824]
  | 4 => [31,225,1794]
  | 5 => [31,225,802]
  | _ => [31,225,1793]

def Form (k : Nat) (T : Finset Line) : Prop :=
  T.card = 4 ∧
  (∀ t ∈ T, condC k (ofMask ((base k).getD 1 0)) (ofMask ((base k).getD 2 0)) t = true) ∧
  (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1 ∧ k ≤ geval F0 t u)

theorem base_good (k : Nat) (hk : k ≤ 6) :
    sk (base k) = {F0, ofMask ((base k).getD 1 0), ofMask ((base k).getD 2 0)} ∧
    F0.card = 5 ∧ (ofMask ((base k).getD 1 0)).card = 4 ∧ (ofMask ((base k).getD 2 0)).card = 4 ∧
      (F0 ∩ ofMask ((base k).getD 1 0)).card = (patOf k).1 ∧
      (F0 ∩ ofMask ((base k).getD 2 0)).card = (patOf k).2.1 ∧
      (ofMask ((base k).getD 1 0) ∩ ofMask ((base k).getD 2 0)).card = (patOf k).2.2.1 ∧
      (F0 ∩ ofMask ((base k).getD 1 0) ∩ ofMask ((base k).getD 2 0)).card = (patOf k).2.2.2 := by
  interval_cases k <;> decide

theorem normalized_pair (k : Nat) (hkBound : k ≤ 6)
    {S : Finset Line} {F A B : Line} (hS : Skelet6 S)
    (hF : S.filter (fun L => L.card = 5) = {F})
    (hA : A ∈ S) (hA4 : A.card = 4) (hB : B ∈ S) (hB4 : B.card = 4) (hAB : A ≠ B)
    (hk : geval F A B = k) (hor : (B ∩ F).card ≤ (A ∩ F).card)
    (hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → k ≤ geval F X Y) :
    ∃ σ : Equiv.Perm P, ∃ T : Finset Line, Form k T ∧ S.map (lineEmb σ) = sk (base k) ∪ T := by
  obtain ⟨hsz, hlin, _, h4⟩ := hS
  have ⟨hbs, hR⟩ := base_good k hkBound
  let bs := base k
  change sk bs = _ at hbs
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
  have hT4 : T.card = 4 := by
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
  have hSmap : S.map (lineEmb σ) = sk bs ∪ T := by
    rw [hbs, hSdec, map_insert, map_insert, map_insert, eF, eA, eB, ← hT]
    ext L; simp only [mem_insert, mem_union, mem_singleton]; tauto
  exact ⟨σ, T, ⟨hT4, hTc, hTp⟩, hSmap⟩

theorem normalize {S : Finset Line} (hS : Skelet6 S) :
    ∃ k ≤ 6, ∃ σ : Equiv.Perm P, ∃ T : Finset Line, Form k T ∧ S.map (lineEmb σ) = sk (base k) ∪ T := by
  have hS' := hS
  obtain ⟨_, hlin, h5, h4⟩ := hS
  obtain ⟨F, hF⟩ := card_eq_one.mp h5
  set Qs := S.filter (fun L => L.card = 4) with hQs
  have hne : Qs.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [h4]; omega : 1 < Qs.card)
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨A0, B0⟩, hp, hpmin⟩ := exists_min_image Qs.offDiag (fun p => geval F p.1 p.2) hne
  obtain ⟨hA0, hB0, hAB0⟩ := mem_offDiag.mp hp
  have hmin0 : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → geval F A0 B0 ≤ geval F X Y := by
    intro X hX Y hY hX4 hY4 hXY
    exact hpmin (X, Y) (mem_offDiag.mpr ⟨mem_filter.mpr ⟨hX, hX4⟩, mem_filter.mpr ⟨hY, hY4⟩, hXY⟩)
  have orient : ∀ A B : Line, A ∈ Qs → B ∈ Qs → A ≠ B → (B ∩ F).card ≤ (A ∩ F).card →
      geval F A B = geval F A0 B0 →
      ∃ k ≤ 6, ∃ σ : Equiv.Perm P, ∃ T : Finset Line, Form k T ∧ S.map (lineEmb σ) = sk (base k) ∪ T := by
    intro A B hA hB hAB hor hEq
    obtain ⟨hAS, hA4⟩ := mem_filter.mp hA
    obtain ⟨hBS, hB4⟩ := mem_filter.mp hB
    have hFm : F ∈ S.filter (fun L => L.card = 5) := by rw [hF]; exact mem_singleton_self F
    obtain ⟨hFS, hF5⟩ := mem_filter.mp hFm
    have neF : ∀ {X : Line}, X.card = 4 → X ≠ F := fun hX e => by rw [e, hF5] at hX; omega
    obtain ⟨h6, -⟩ := pat_of_geval (hlin A hAS F hFS (neF hA4)) (hlin B hBS F hFS (neF hB4))
      (hlin A hAS B hBS hAB) hor
    refine ⟨geval F A B, h6, normalized_pair _ h6 hS' hF hAS hA4 hBS hB4 hAB rfl hor ?_⟩
    rw [hEq]
    exact hmin0
  by_cases hor : (B0 ∩ F).card ≤ (A0 ∩ F).card
  · exact orient A0 B0 hA0 hB0 hAB0 hor rfl
  · exact orient B0 A0 hB0 hA0 (Ne.symm hAB0) (by omega) (geval_symm F B0 A0)

theorem normalized_star
    (cover : ∀ k ≤ 6, ∀ T : Finset Line, Form k T →
      ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
        (sk (base k) ∪ T).map (lineEmb e) = c.lines)
    (Q : Finset Line) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hS : Skelet6 (Q.filter (fun L => 4 ≤ L.card))) : EFLF3.Degenerate 12 Q := by
  obtain ⟨k, hk, p, T, hT, hForm⟩ := normalize hS
  obtain ⟨e, c, hc, he⟩ := cover k hk T hT
  have trans : (Q.filter (fun L => 4 ≤ L.card)).map (lineEmb (p.trans e)) = c.lines := by
    rw [← hForm] at he
    rw [← he, map_map]
    congr 1
    ext L : 1
    exact lineEmb_trans e p L
  apply EFLSK.star_transport c hc Q size linear (p.trans e)
  rw [← trans, map_eq_image]
  congr 1
  funext L
  rw [lineEmb_apply, map_eq_image]
  rfl

end EFLQ6
