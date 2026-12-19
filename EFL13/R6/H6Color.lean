module
public import EFL13.R6.C1Census
@[expose] public section

/-!
# Universele 6-kleuringsstelling voor 6-punts lineaire ruimten met r ≤ 2 ankerklieken

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé en lokaal.

Kernstelling (`space6_r2_six_colorable`):
Elke lineaire ruimte `S` op `Fin 6` (lijnen van grootte `2 ≤ |M| ≤ 5`) voorzien van een
ankertoewijzing `anc : Finset (Fin 6) → Option (Fin 6)` waarbij elk anker hoogstens 2
(noodzakelijk puntdisjuncte) lijnen draagt (`r ≤ 2`), is geldig 6-kleurbaar op zowel
puntconflicten als ankerconflicten.

Bewijs per meetkundige hoofdstructuur (nul enumeratie over ankertoewijzingen):
1. `K₆` (alle lijnen grootte 2): 6 expliciete 1-factorisaties `F0..F5` + `C₆`-duivenhokprincipe
   (`2 |P| ≤ 12` → minstens één `F_k` heeft `≤ 2` ankerconflicten → 1 disjunct paar naar kleur 5).
2. `|T| = 5`: precies 6 lijnen → injectieve kleuring.
3. `|T| = 4`:
   - met 3-lijn `{0, 4, 5}`: `T → 4`, `{0, 4, 5} → 5`, en 2 disjuncte 3-kleuringen van `K_{3,2}`
     (`≤ 1` conflict → verplaats 1 rand naar kleur 3);
   - met 2-lijn `{4, 5}`: `T → 4`, `{4, 5} → 5`, en 9 derangementen van `Fin 4` voor `K_{4,2}`
     (altijd 0 conflicten in minstens één derangement).
4. `max |M| = 3` (`T = {0, 1, 2}`, `Z = {3, 4, 5}`):
   - disjuncte 3-lijn `Z ∈ S`: `T → 4`, `Z → 5`, Even/Odd op `K_{3,3}` + `C₆`-duivenhokprincipe;
   - unieke 3-lijn `T`: Even/Odd op `K_{3,3}` (`{0, 1, 2}`) + verschuiving naar `Z`-driehoek `{3, 4, 5}`;
   - 2, 3 of 4 snijdende 3-lijnen (`T₁ = {0,1,2}`, `T₂ = {0,3,4}`): vaste `star(5)` + expliciete uitbreiding.

Onderaan staat de directe brug `hp_sub_r2_six_colorable` naar deelverzamelingen van `Hp F L` op
een 6-punts buitenverzameling `Y = (univ \ L).erase x₀` (inclusief Type 2B met ontbrekend paar `{u₀, v₀}`).
-/

namespace EFL13Rank6
open Finset LL

/-! ## 1. Definitie van een 6-punts lineaire ruimte en permutatietransport -/

structure LinearSpace6 (S : Finset (Finset (Fin 6))) : Prop where
  size_ge : ∀ M ∈ S, 2 ≤ M.card
  size_le : ∀ M ∈ S, M.card ≤ 5
  linear : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1
  covers : ∀ u v : Fin 6, u ≠ v → ∃ M ∈ S, u ∈ M ∧ v ∈ M

theorem ls6_eq {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    {M N : Finset (Fin 6)} (hM : M ∈ S) (hN : N ∈ S) {u v : Fin 6} (huv : u ≠ v)
    (huM : u ∈ M) (hvM : v ∈ M) (huN : u ∈ N) (hvN : v ∈ N) : M = N := by
  by_contra hne
  have hsub : ({u, v} : Finset (Fin 6)) ⊆ M ∩ N := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_inter.2 ⟨huM, huN⟩
    · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hvM, hvN⟩
  have h2 : 2 ≤ (M ∩ N).card := by rw [← card_pair huv]; exact card_le_card hsub
  have h1 := hS.linear M hM N hN hne
  omega

theorem ls6_map_equiv {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (π : Equiv.Perm (Fin 6)) :
    LinearSpace6 (S.image (fun M => M.map π.toEmbedding)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M' hM'
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]; exact hS.size_ge M hM
  · intro M' hM'
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]; exact hS.size_le M hM
  · intro M' hM' N' hN' hne
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    obtain ⟨N, hN, rfl⟩ := mem_image.1 hN'
    have hMN : M ≠ N := fun h => hne (by rw [h])
    rw [← map_inter, card_map]
    exact hS.linear M hM N hN hMN
  · intro u v huv
    have hne : π.symm u ≠ π.symm v := fun h => huv (by simpa using congrArg π h)
    obtain ⟨M, hM, hu, hv⟩ := hS.covers (π.symm u) (π.symm v) hne
    refine ⟨M.map π.toEmbedding, mem_image.2 ⟨M, hM, rfl⟩, ?_, ?_⟩
    · rw [mem_map]; exact ⟨π.symm u, hu, by simp⟩
    · rw [mem_map]; exact ⟨π.symm v, hv, by simp⟩

/-- Transport van 6-kleurbaarheid langs een puntpermutatie `π : Perm (Fin 6)`. -/
theorem six_col_of_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (π : Equiv.Perm (Fin 6))
    (hcol : ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M' ∈ S.image (fun M => M.map π.toEmbedding),
      ∀ N' ∈ S.image (fun M => M.map π.toEmbedding),
      M' ≠ N' →
      (¬ Disjoint M' N' ∨ ∃ k, anc (M'.map π.symm.toEmbedding) = some k ∧
        anc (N'.map π.symm.toEmbedding) = some k) →
      c M' ≠ c N') :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  obtain ⟨c, hc⟩ := hcol
  refine ⟨fun M => c (M.map π.toEmbedding), ?_⟩
  intro M hM N hN hne hconf
  have hmap_inv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  have hne' : M.map π.toEmbedding ≠ N.map π.toEmbedding := by
    intro h; apply hne
    have := congrArg (fun A => A.map π.symm.toEmbedding) h
    simpa [hmap_inv] using this
  apply hc (M.map π.toEmbedding) (mem_image.2 ⟨M, hM, rfl⟩)
    (N.map π.toEmbedding) (mem_image.2 ⟨N, hN, rfl⟩) hne'
  rcases hconf with hnd | ⟨k, hk1, hk2⟩
  · left; rwa [disjoint_map]
  · right; exact ⟨k, by rw [hmap_inv]; exact hk1, by rw [hmap_inv]; exact hk2⟩

theorem anc_card_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (π : Equiv.Perm (Fin 6)) :
    ∀ k : Fin 6,
      ((S.image (fun M => M.map π.toEmbedding)).filter
        (fun M' => anc (M'.map π.symm.toEmbedding) = some k)).card ≤ 2 := by
  intro k
  have hmap_inv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  have hsub : (S.image (fun M => M.map π.toEmbedding)).filter
      (fun M' => anc (M'.map π.symm.toEmbedding) = some k) ⊆
      (S.filter (fun M => anc M = some k)).image (fun M => M.map π.toEmbedding) := by
    intro M' hM'
    obtain ⟨himg, hanc⟩ := mem_filter.1 hM'
    obtain ⟨M, hM, rfl⟩ := mem_image.1 himg
    rw [hmap_inv] at hanc
    exact mem_image.2 ⟨M, mem_filter.2 ⟨hM, hanc⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (hanc_card k))

theorem anc_disj_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    (π : Equiv.Perm (Fin 6)) :
    ∀ M' ∈ S.image (fun M => M.map π.toEmbedding),
    ∀ N' ∈ S.image (fun M => M.map π.toEmbedding),
    M' ≠ N' → ∀ k, anc (M'.map π.symm.toEmbedding) = some k →
      anc (N'.map π.symm.toEmbedding) = some k → Disjoint M' N' := by
  have hmap_inv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  intro M' hM' N' hN' hne k h1 h2
  obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
  obtain ⟨N, hN, rfl⟩ := mem_image.1 hN'
  rw [hmap_inv] at h1 h2
  rw [disjoint_map]
  exact hanc_disj M hM N hN (fun h => hne (by rw [h])) k h1 h2

/-! ## 2. Geval 1: K₆ (alle lijnen van grootte 2) via 6 eenfactorisaties + C₆-duivenhokprincipe -/

private def k6OfacMat : Fin 6 → Fin 6 → Fin 6 → Fin 5
  | 0, 0, 1 => 0 | 0, 0, 2 => 1 | 0, 0, 3 => 2 | 0, 0, 4 => 3 | 0, 0, 5 => 4
  | 0, 1, 0 => 0 | 0, 1, 2 => 4 | 0, 1, 3 => 3 | 0, 1, 4 => 1 | 0, 1, 5 => 2
  | 0, 2, 0 => 1 | 0, 2, 1 => 4 | 0, 2, 3 => 0 | 0, 2, 4 => 2 | 0, 2, 5 => 3
  | 0, 3, 0 => 2 | 0, 3, 1 => 3 | 0, 3, 2 => 0 | 0, 3, 4 => 4 | 0, 3, 5 => 1
  | 0, 4, 0 => 3 | 0, 4, 1 => 1 | 0, 4, 2 => 2 | 0, 4, 3 => 4 | 0, 4, 5 => 0
  | 0, 5, 0 => 4 | 0, 5, 1 => 2 | 0, 5, 2 => 3 | 0, 5, 3 => 1 | 0, 5, 4 => 0
  | 1, 0, 1 => 0 | 1, 0, 2 => 1 | 1, 0, 3 => 2 | 1, 0, 4 => 3 | 1, 0, 5 => 4
  | 1, 1, 0 => 0 | 1, 1, 2 => 3 | 1, 1, 3 => 4 | 1, 1, 4 => 2 | 1, 1, 5 => 1
  | 1, 2, 0 => 1 | 1, 2, 1 => 3 | 1, 2, 3 => 0 | 1, 2, 4 => 4 | 1, 2, 5 => 2
  | 1, 3, 0 => 2 | 1, 3, 1 => 4 | 1, 3, 2 => 0 | 1, 3, 4 => 1 | 1, 3, 5 => 3
  | 1, 4, 0 => 3 | 1, 4, 1 => 2 | 1, 4, 2 => 4 | 1, 4, 3 => 1 | 1, 4, 5 => 0
  | 1, 5, 0 => 4 | 1, 5, 1 => 1 | 1, 5, 2 => 2 | 1, 5, 3 => 3 | 1, 5, 4 => 0
  | 2, 0, 1 => 0 | 2, 0, 2 => 1 | 2, 0, 3 => 2 | 2, 0, 4 => 3 | 2, 0, 5 => 4
  | 2, 1, 0 => 0 | 2, 1, 2 => 4 | 2, 1, 3 => 1 | 2, 1, 4 => 2 | 2, 1, 5 => 3
  | 2, 2, 0 => 1 | 2, 2, 1 => 4 | 2, 2, 3 => 3 | 2, 2, 4 => 0 | 2, 2, 5 => 2
  | 2, 3, 0 => 2 | 2, 3, 1 => 1 | 2, 3, 2 => 3 | 2, 3, 4 => 4 | 2, 3, 5 => 0
  | 2, 4, 0 => 3 | 2, 4, 1 => 2 | 2, 4, 2 => 0 | 2, 4, 3 => 4 | 2, 4, 5 => 1
  | 2, 5, 0 => 4 | 2, 5, 1 => 3 | 2, 5, 2 => 2 | 2, 5, 3 => 0 | 2, 5, 4 => 1
  | 3, 0, 1 => 0 | 3, 0, 2 => 1 | 3, 0, 3 => 2 | 3, 0, 4 => 3 | 3, 0, 5 => 4
  | 3, 1, 0 => 0 | 3, 1, 2 => 2 | 3, 1, 3 => 3 | 3, 1, 4 => 4 | 3, 1, 5 => 1
  | 3, 2, 0 => 1 | 3, 2, 1 => 2 | 3, 2, 3 => 4 | 3, 2, 4 => 0 | 3, 2, 5 => 3
  | 3, 3, 0 => 2 | 3, 3, 1 => 3 | 3, 3, 2 => 4 | 3, 3, 4 => 1 | 3, 3, 5 => 0
  | 3, 4, 0 => 3 | 3, 4, 1 => 4 | 3, 4, 2 => 0 | 3, 4, 3 => 1 | 3, 4, 5 => 2
  | 3, 5, 0 => 4 | 3, 5, 1 => 1 | 3, 5, 2 => 3 | 3, 5, 3 => 0 | 3, 5, 4 => 2
  | 4, 0, 1 => 0 | 4, 0, 2 => 1 | 4, 0, 3 => 2 | 4, 0, 4 => 3 | 4, 0, 5 => 4
  | 4, 1, 0 => 0 | 4, 1, 2 => 3 | 4, 1, 3 => 1 | 4, 1, 4 => 4 | 4, 1, 5 => 2
  | 4, 2, 0 => 1 | 4, 2, 1 => 3 | 4, 2, 3 => 4 | 4, 2, 4 => 2 | 4, 2, 5 => 0
  | 4, 3, 0 => 2 | 4, 3, 1 => 1 | 4, 3, 2 => 4 | 4, 3, 4 => 0 | 4, 3, 5 => 3
  | 4, 4, 0 => 3 | 4, 4, 1 => 4 | 4, 4, 2 => 2 | 4, 4, 3 => 0 | 4, 4, 5 => 1
  | 4, 5, 0 => 4 | 4, 5, 1 => 2 | 4, 5, 2 => 0 | 4, 5, 3 => 3 | 4, 5, 4 => 1
  | 5, 0, 1 => 0 | 5, 0, 2 => 1 | 5, 0, 3 => 2 | 5, 0, 4 => 3 | 5, 0, 5 => 4
  | 5, 1, 0 => 0 | 5, 1, 2 => 2 | 5, 1, 3 => 4 | 5, 1, 4 => 1 | 5, 1, 5 => 3
  | 5, 2, 0 => 1 | 5, 2, 1 => 2 | 5, 2, 3 => 3 | 5, 2, 4 => 4 | 5, 2, 5 => 0
  | 5, 3, 0 => 2 | 5, 3, 1 => 4 | 5, 3, 2 => 3 | 5, 3, 4 => 0 | 5, 3, 5 => 1
  | 5, 4, 0 => 3 | 5, 4, 1 => 1 | 5, 4, 2 => 4 | 5, 4, 3 => 0 | 5, 4, 5 => 2
  | 5, 5, 0 => 4 | 5, 5, 1 => 3 | 5, 5, 2 => 0 | 5, 5, 3 => 1 | 5, 5, 4 => 2
  | _, _, _ => 0

private noncomputable def k6Ofac (k : Fin 6) (M : Finset (Fin 6)) : Fin 5 :=
  match M.toList with
  | [u, v] => k6OfacMat k u v
  | _ => 0

private theorem k6OfacMat_symm : ∀ k u v : Fin 6, k6OfacMat k u v = k6OfacMat k v u := by
  decide

private theorem k6OfacMat_proper :
    ∀ k u v w : Fin 6, u ≠ v → u ≠ w → v ≠ w → k6OfacMat k u v ≠ k6OfacMat k u w := by
  decide

private theorem k6Ofac_pair (k : Fin 6) {u v : Fin 6} (huv : u ≠ v) :
    k6Ofac k ({u, v} : Finset (Fin 6)) = k6OfacMat k u v := by
  unfold k6Ofac
  have hlen : ({u, v} : Finset (Fin 6)).toList.length = 2 := by
    rw [length_toList, card_pair huv]
  match hl : ({u, v} : Finset (Fin 6)).toList with
  | [a, b] =>
    have ha : a ∈ ({u, v} : Finset (Fin 6)) := mem_toList.1 (by rw [hl]; simp)
    have hb : b ∈ ({u, v} : Finset (Fin 6)) := mem_toList.1 (by rw [hl]; simp)
    have hnd : ([a, b] : List (Fin 6)).Nodup := hl ▸ nodup_toList _
    have hab : a ≠ b := by simpa using hnd
    rcases mem_insert.1 ha with ha | ha
    · rw [ha] at hab ⊢
      rcases mem_insert.1 hb with hb | hb
      · exact absurd hb.symm hab
      · rw [mem_singleton.1 hb]
    · rw [mem_singleton.1 ha] at hab ⊢
      rcases mem_insert.1 hb with hb | hb
      · rw [hb]; exact k6OfacMat_symm k v u
      · exact absurd (mem_singleton.1 hb).symm hab
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | _ :: _ :: _ :: _ => simp [hl] at hlen

private theorem card_filter_fin6 (p : Fin 6 → Bool) :
    ((univ : Finset (Fin 6)).filter (fun k => p k = true)).card =
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).countP p := by
  have hnd : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup := by decide
  have hmem : ∀ x : Fin 6, x ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  have hfilt : (univ : Finset (Fin 6)).filter (fun k => p k = true) =
      (([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter p).toFinset := by
    ext x
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter]
    exact ⟨fun hp => ⟨hmem x, hp⟩, fun h => h.2⟩
  rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private def k6ConfCheck : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun a =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun b =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun c =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun d =>
    if a != b && a != c && a != d && b != c && b != d && c != d then
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).countP
        (fun k => k6OfacMat k a b == k6OfacMat k c d) == 2
    else true

private theorem k6ConfCheck_ok : k6ConfCheck = true := by decide

private theorem k6OfacMat_conf_two_list
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).countP
      (fun k => k6OfacMat k a b == k6OfacMat k c d) = 2 := by
  have hmem : ∀ x : Fin 6, x ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  have h1 := List.all_eq_true.1 k6ConfCheck_ok a (hmem a)
  have h2 := List.all_eq_true.1 h1 b (hmem b)
  have h3 := List.all_eq_true.1 h2 c (hmem c)
  have h4 := List.all_eq_true.1 h3 d (hmem d)
  have hcond : (a != b && a != c && a != d && b != c && b != d && c != d) = true := by
    simp [hab, hac, had, hbc, hbd, hcd]
  rw [hcond] at h4; simp at h4; exact h4

private theorem k6OfacMat_conf_two
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((univ : Finset (Fin 6)).filter (fun k => k6OfacMat k a b = k6OfacMat k c d)).card = 2 := by
  have heq : (univ : Finset (Fin 6)).filter (fun k => k6OfacMat k a b = k6OfacMat k c d) =
      (univ : Finset (Fin 6)).filter (fun k => (k6OfacMat k a b == k6OfacMat k c d) = true) := by
    ext k; simp only [mem_filter, mem_univ, true_and, beq_iff_eq]
  rw [heq, card_filter_fin6]
  exact k6OfacMat_conf_two_list a b c d hab hac had hbc hbd hcd

private theorem k6Ofac_third_edge (k : Fin 6) {M N R : Finset (Fin 6)}
    (hM : M.card = 2) (hN : N.card = 2) (hR : R.card = 2)
    (hMN : Disjoint M N) (hMR : Disjoint M R) (hNR : Disjoint N R)
    (hcol : k6Ofac k M = k6Ofac k N) :
    k6Ofac k R = k6Ofac k M := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hM
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hN
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hR
  rw [k6Ofac_pair k hab, k6Ofac_pair k hcd] at hcol
  rw [k6Ofac_pair k hxy, k6Ofac_pair k hab]
  have hinj : Set.InjOn (fun u => k6OfacMat k x u) ((univ : Finset (Fin 6)).erase x : Set (Fin 6)) := by
    intro u hu v hv hEq
    by_contra huv
    have hux : u ≠ x := (mem_erase.1 hu).1
    have hvx : v ≠ x := (mem_erase.1 hv).1
    exact k6OfacMat_proper k x u v hux.symm hvx.symm huv hEq
  have himg : ((univ : Finset (Fin 6)).erase x).image (fun u => k6OfacMat k x u) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have hmem_col : k6OfacMat k a b ∈ ((univ : Finset (Fin 6)).erase x).image (fun u => k6OfacMat k x u) := by
    rw [himg]; exact mem_univ _
  obtain ⟨u, hu, hucol⟩ := mem_image.1 hmem_col
  have hux : u ≠ x := (mem_erase.1 hu).1
  have hne_a : u ≠ a := by
    intro hua; rw [hua] at hucol
    have hxa : x ≠ a := fun h => disjoint_left.1 hMR (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hxb : x ≠ b := fun h => disjoint_left.1 hMR (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    exact k6OfacMat_proper k a x b hxa.symm hab hxb ((k6OfacMat_symm k x a).symm.trans hucol)
  have hne_b : u ≠ b := by
    intro hub; rw [hub] at hucol
    have hxb : x ≠ b := fun h => disjoint_left.1 hMR (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hxa : x ≠ a := fun h => disjoint_left.1 hMR (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    exact k6OfacMat_proper k b x a hxb.symm hab.symm hxa
      (((k6OfacMat_symm k x b).symm.trans hucol).trans (k6OfacMat_symm k a b))
  have hne_c : u ≠ c := by
    intro huc; rw [huc] at hucol
    have hxc : x ≠ c := fun h => disjoint_left.1 hNR (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hxd : x ≠ d := fun h => disjoint_left.1 hNR (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    exact k6OfacMat_proper k c x d hxc.symm hcd hxd (((k6OfacMat_symm k x c).symm.trans hucol).trans hcol)
  have hne_d : u ≠ d := by
    intro hud; rw [hud] at hucol
    have hxd : x ≠ d := fun h => disjoint_left.1 hNR (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hxc : x ≠ c := fun h => disjoint_left.1 hNR (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    exact k6OfacMat_proper k d x c hxd.symm hcd.symm hxc
      ((((k6OfacMat_symm k x d).symm.trans hucol).trans hcol).trans (k6OfacMat_symm k c d))
  have huniv : ({a, b} ∪ {c, d} ∪ {x, y} : Finset (Fin 6)) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hMR, hNR⟩),
      card_union_of_disjoint hMN, card_pair hab, card_pair hcd, card_pair hxy, Fintype.card_fin]
  have hu_in : u ∈ ({a, b} ∪ {c, d} ∪ {x, y} : Finset (Fin 6)) := by rw [huniv]; exact mem_univ _
  have huy : u = y := by
    rcases mem_union.1 hu_in with h1 | h2
    · rcases mem_union.1 h1 with h1a | h1b
      · rcases mem_insert.1 h1a with rfl | h1a
        · exact absurd rfl hne_a
        · exact absurd (mem_singleton.1 h1a) hne_b
      · rcases mem_insert.1 h1b with rfl | h1b
        · exact absurd rfl hne_c
        · exact absurd (mem_singleton.1 h1b) hne_d
    · rcases mem_insert.1 h2 with rfl | h2
      · exact absurd rfl hux
      · exact mem_singleton.1 h2
  rw [← huy]; exact hucol

private theorem k6Ofac_c6_disj (k : Fin 6) {M1 N1 M2 N2 : Finset (Fin 6)}
    (hM1 : M1.card = 2) (hN1 : N1.card = 2) (hM2 : M2.card = 2) (hN2 : N2.card = 2)
    (hdisj1 : Disjoint M1 N1) (hdisj2 : Disjoint M2 N2)
    (hcol1 : k6Ofac k M1 = k6Ofac k N1) (hcol2 : k6Ofac k M2 = k6Ofac k N2)
    (hne_col : k6Ofac k M1 ≠ k6Ofac k M2) :
    Disjoint M1 M2 ∨ Disjoint M1 N2 ∨ Disjoint N1 M2 ∨ Disjoint N1 N2 := by
  by_contra hno
  push Not at hno
  obtain ⟨h11, h12, h21, h22⟩ := hno
  have hsub_of_hits : ∀ A : Finset (Fin 6), A.card = 2 → ¬ Disjoint M1 A → ¬ Disjoint N1 A →
      A ⊆ M1 ∪ N1 := by
    intro A hA2 ha1 ha2
    obtain ⟨x, hx1, hxA⟩ := not_disjoint_iff.1 ha1
    obtain ⟨y, hy1, hyA⟩ := not_disjoint_iff.1 ha2
    have hxy : x ≠ y := fun h => disjoint_left.1 hdisj1 hx1 (h ▸ hy1)
    have hAeq : ({x, y} : Finset (Fin 6)) = A :=
      eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz
        · exact hxA
        · rw [mem_singleton.1 hz]; exact hyA) (by rw [card_pair hxy, hA2])
    rw [← hAeq]
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact mem_union_left _ hx1
    · rw [mem_singleton.1 hz]; exact mem_union_right _ hy1
  have hUeq : M2 ∪ N2 = M1 ∪ N1 := by
    apply eq_of_subset_of_card_le (union_subset (hsub_of_hits M2 hM2 h11 h21) (hsub_of_hits N2 hN2 h12 h22))
    rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, hM1, hN1, hM2, hN2]
  let R : Finset (Fin 6) := univ \ (M1 ∪ N1)
  have hR2 : R.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hdisj1, hM1, hN1]
  have hRdisj1 : Disjoint (M1 ∪ N1) R := disjoint_sdiff_self_right
  have hRdisj2 : Disjoint (M2 ∪ N2) R := hUeq ▸ hRdisj1
  have h1 := k6Ofac_third_edge k hM1 hN1 hR2 hdisj1
    (disjoint_union_left.1 hRdisj1).1 (disjoint_union_left.1 hRdisj1).2 hcol1
  have h2 := k6Ofac_third_edge k hM2 hN2 hR2 hdisj2
    (disjoint_union_left.1 hRdisj2).1 (disjoint_union_left.1 hRdisj2).2 hcol2
  exact hne_col (h1.symm.trans h2)

private theorem k6Ofac_conf_card_eq_two {M N : Finset (Fin 6)}
    (hM : M.card = 2) (hN : N.card = 2) (hdisj : Disjoint M N) :
    ((univ : Finset (Fin 6)).filter (fun k => k6Ofac k M = k6Ofac k N)).card = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hM
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hN
  have hac : a ≠ c := fun h => disjoint_left.1 hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
  have had : a ≠ d := fun h => disjoint_left.1 hdisj (mem_insert_self _ _)
    (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hbc : b ≠ c := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self _))
    (h ▸ mem_insert_self _ _)
  have hbd : b ≠ d := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self _))
    (h ▸ mem_insert_of_mem (mem_singleton_self _))
  simpa only [k6Ofac_pair _ hab, k6Ofac_pair _ hcd] using
    k6OfacMat_conf_two a b c d hab hac had hbc hbd hcd

private theorem k6Ofac_proper {M N : Finset (Fin 6)} (k : Fin 6)
    (hM : M.card = 2) (hN : N.card = 2) (hne : M ≠ N) (hnd : ¬ Disjoint M N) :
    k6Ofac k M ≠ k6Ofac k N := by
  obtain ⟨x, hxM, hxN⟩ := not_disjoint_iff.1 hnd
  have hM1 : (M.erase x).card = 1 := by rw [card_erase_of_mem hxM, hM]
  have hN1 : (N.erase x).card = 1 := by rw [card_erase_of_mem hxN, hN]
  obtain ⟨u, hu⟩ := card_eq_one.1 hM1
  obtain ⟨v, hv⟩ := card_eq_one.1 hN1
  have hux : u ≠ x := (mem_erase.1 (hu ▸ mem_singleton_self u)).1
  have hvx : v ≠ x := (mem_erase.1 (hv ▸ mem_singleton_self v)).1
  have hMeq : M = {x, u} := by rw [← insert_erase hxM, hu]
  have hNeq : N = {x, v} := by rw [← insert_erase hxN, hv]
  have huv : u ≠ v := fun h => hne (by rw [hMeq, hNeq, h])
  rw [hMeq, hNeq, k6Ofac_pair k hux.symm, k6Ofac_pair k hvx.symm]
  exact k6OfacMat_proper k x u v hux.symm hvx.symm huv

theorem k6_r2_six_colorable {S : Finset (Finset (Fin 6))}
    (h2 : ∀ M ∈ S, M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  -- Ankerklassen met precies 2 lijnen:
  let cls (a : Fin 6) : Finset (Finset (Fin 6)) := S.filter (fun M => anc M = some a)
  let P : Finset (Fin 6) := univ.filter (fun a => (cls a).card = 2)
  let bad (k : Fin 6) : Finset (Fin 6) :=
    P.filter (fun a => ∃ M ∈ cls a, ∃ N ∈ cls a, M ≠ N ∧ k6Ofac k M = k6Ofac k N)
  -- Dubbele telling over (k, a): elke a ∈ P botst in precies 2 eenfactorisaties k!
  have hper_a : ∀ a ∈ P, ((univ : Finset (Fin 6)).filter (fun k => a ∈ bad k)).card = 2 := by
    intro a haP
    have hcard2 : (cls a).card = 2 := (mem_filter.1 haP).2
    obtain ⟨M, N, hMN, hclseq⟩ := card_eq_two.1 hcard2
    have hMcl : M ∈ cls a := hclseq ▸ mem_insert_self _ _
    have hNcl : N ∈ cls a := hclseq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hMS : M ∈ S := (mem_filter.1 hMcl).1
    have hNS : N ∈ S := (mem_filter.1 hNcl).1
    have hdisj : Disjoint M N :=
      hanc_disj M hMS N hNS hMN a (mem_filter.1 hMcl).2 (mem_filter.1 hNcl).2
    have heq : (univ : Finset (Fin 6)).filter (fun k => a ∈ bad k) =
        (univ : Finset (Fin 6)).filter (fun k => k6Ofac k M = k6Ofac k N) := by
      ext k; simp only [mem_filter, mem_univ, true_and, bad, haP]
      constructor
      · rintro ⟨M', hM', N', hN', hne, hcol⟩
        rw [hclseq] at hM' hN'
        rcases mem_insert.1 hM' with rfl | hM'
        · rcases mem_insert.1 hN' with rfl | hN'
          · exact absurd rfl hne
          · rw [mem_singleton.1 hN'] at hcol; exact hcol
        · rw [mem_singleton.1 hM'] at hcol hne
          rcases mem_insert.1 hN' with rfl | hN'
          · exact hcol.symm
          · exact absurd (mem_singleton.1 hN').symm hne
      · intro hcol; exact ⟨M, hMcl, N, hNcl, hMN, hcol⟩
    rw [heq]
    exact k6Ofac_conf_card_eq_two (h2 M hMS) (h2 N hNS) hdisj
  have hsum : ∑ k : Fin 6, (bad k).card = 2 * P.card := by
    have hswap : ∑ k : Fin 6, (bad k).card =
        ∑ a ∈ P, ((univ : Finset (Fin 6)).filter (fun k => a ∈ bad k)).card := by
      have hbad_sub : ∀ k, bad k ⊆ P := fun k => filter_subset _ _
      calc ∑ k : Fin 6, (bad k).card
          = ∑ k : Fin 6, ∑ a ∈ P, if a ∈ bad k then 1 else 0 := by
              apply sum_congr rfl; intro k _
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (hbad_sub k), card_eq_sum_ones]
        _ = ∑ a ∈ P, ∑ k : Fin 6, if a ∈ bad k then 1 else 0 := sum_comm
        _ = ∑ a ∈ P, ((univ : Finset (Fin 6)).filter (fun k => a ∈ bad k)).card := by
              apply sum_congr rfl; intro a _
              rw [← sum_filter, card_eq_sum_ones]
    rw [hswap, sum_congr rfl hper_a, sum_const]; simp [mul_comm]
  have hPle6 : P.card ≤ 6 := (card_le_univ P).trans (by simp)
  -- Duivenhokprincipe: ∃ k : Fin 6 met (bad k).card ≤ 2!
  have hexk : ∃ k : Fin 6, (bad k).card ≤ 2 := by
    by_contra hno; push Not at hno
    have hlow : 6 * 3 ≤ ∑ k : Fin 6, (bad k).card := by
      have := card_nsmul_le_sum (univ : Finset (Fin 6)) (fun k => (bad k).card) 3
        (fun k _ => hno k)
      simpa using this
    omega
  obtain ⟨k, hbad_le2⟩ := hexk
  -- Helper: elk kleurconflict in f_k binnen S komt van een anker a ∈ bad k:
  have hbad_mem : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ a, anc M = some a → anc N = some a →
      k6Ofac k M = k6Ofac k N → a ∈ bad k := by
    intro M hMS N hNS hne a h1 h2 hcol
    have hMcl : M ∈ cls a := mem_filter.2 ⟨hMS, h1⟩
    have hNcl : N ∈ cls a := mem_filter.2 ⟨hNS, h2⟩
    have hge2 : 2 ≤ (cls a).card := by
      rw [← card_pair hne]; apply card_le_card
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hMcl
      · rw [mem_singleton.1 hz]; exact hNcl
    have haP : a ∈ P := mem_filter.2 ⟨mem_univ _, le_antisymm (hanc_card a) hge2⟩
    exact mem_filter.2 ⟨haP, M, hMcl, N, hNcl, hne, hcol⟩
  -- Gevalsplitsing op (bad k).card ∈ {0, 1, 2}:
  by_cases h0 : (bad k).card = 0
  · refine ⟨fun M => (k6Ofac k M).castSucc, ?_⟩
    intro M hMS N hNS hne hconf hEq
    have hEq5 : k6Ofac k M = k6Ofac k N := Fin.castSucc_injective 5 hEq
    rcases hconf with hnd | ⟨a, h1, h2⟩
    · exact k6Ofac_proper k (h2 M hMS) (h2 N hNS) hne hnd hEq5
    · have := hbad_mem M hMS N hNS hne a h1 h2 hEq5
      rw [card_eq_zero.1 h0] at this; exact notMem_empty _ this
  by_cases h1c : (bad k).card = 1
  · obtain ⟨a1, ha1eq⟩ := card_eq_one.1 h1c
    have ha1 : a1 ∈ bad k := ha1eq ▸ mem_singleton_self a1
    have ha1P : a1 ∈ P := (mem_filter.1 ha1).1
    obtain ⟨M1, N1, hMN1, hcl1⟩ := card_eq_two.1 (mem_filter.1 ha1P).2
    -- Herkleur M1 naar kleur 5!
    refine ⟨fun M => if M = M1 then 5 else (k6Ofac k M).castSucc, ?_⟩
    intro M hMS N hNS hne hconf hEq
    by_cases hM1 : M = M1 <;> by_cases hN1 : N = M1
    · exact hne (hM1.trans hN1.symm)
    · dsimp only at hEq; rw [ite_eq_left hM1, ite_eq_right hN1] at hEq
      exact (Fin.castSucc_lt_last _).ne hEq.symm
    · dsimp only at hEq; rw [ite_eq_right hM1, ite_eq_left hN1] at hEq
      exact (Fin.castSucc_lt_last _).ne hEq
    · dsimp only at hEq; rw [ite_eq_right hM1, ite_eq_right hN1] at hEq
      have hEq5 : k6Ofac k M = k6Ofac k N := Fin.castSucc_injective 5 hEq
      rcases hconf with hnd | ⟨a, haM, haN⟩
      · exact k6Ofac_proper k (h2 M hMS) (h2 N hNS) hne hnd hEq5
      · have habad := hbad_mem M hMS N hNS hne a haM haN hEq5
        rw [ha1eq, mem_singleton] at habad; rw [habad] at haM haN
        have hMcl : M ∈ cls a1 := mem_filter.2 ⟨hMS, haM⟩
        have hNcl : N ∈ cls a1 := mem_filter.2 ⟨hNS, haN⟩
        rw [hcl1] at hMcl hNcl
        rcases mem_insert.1 hMcl with rfl | hMcl
        · exact hM1 rfl
        · rcases mem_insert.1 hNcl with rfl | hNcl
          · exact hN1 rfl
          · exact hne ((mem_singleton.1 hMcl).trans (mem_singleton.1 hNcl).symm)
  · -- (bad k).card = 2: C₆-duivenhokprincipe geeft een disjunct paar (E1, E2) voor kleur 5!
    have h2c : (bad k).card = 2 := by omega
    obtain ⟨a1, a2, ha12, hbeq⟩ := card_eq_two.1 h2c
    have ha1 : a1 ∈ bad k := hbeq ▸ mem_insert_self _ _
    have ha2 : a2 ∈ bad k := hbeq ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨ha1P, _, _, _, _, _, _⟩ := mem_filter.1 ha1
    obtain ⟨ha2P, _, _, _, _, _, _⟩ := mem_filter.1 ha2
    obtain ⟨M1, N1, hMN1, hcl1⟩ := card_eq_two.1 (mem_filter.1 ha1P).2
    obtain ⟨M2, N2, hMN2, hcl2⟩ := card_eq_two.1 (mem_filter.1 ha2P).2
    have hM1cl : M1 ∈ cls a1 := hcl1 ▸ mem_insert_self _ _
    have hN1cl : N1 ∈ cls a1 := hcl1 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hM2cl : M2 ∈ cls a2 := hcl2 ▸ mem_insert_self _ _
    have hN2cl : N2 ∈ cls a2 := hcl2 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hM1S : M1 ∈ S := (mem_filter.1 hM1cl).1
    have hN1S : N1 ∈ S := (mem_filter.1 hN1cl).1
    have hM2S : M2 ∈ S := (mem_filter.1 hM2cl).1
    have hN2S : N2 ∈ S := (mem_filter.1 hN2cl).1
    have hdisj1 : Disjoint M1 N1 :=
      hanc_disj M1 hM1S N1 hN1S hMN1 a1 (mem_filter.1 hM1cl).2 (mem_filter.1 hN1cl).2
    have hdisj2 : Disjoint M2 N2 :=
      hanc_disj M2 hM2S N2 hN2S hMN2 a2 (mem_filter.1 hM2cl).2 (mem_filter.1 hN2cl).2
    have hcol1 : k6Ofac k M1 = k6Ofac k N1 := by
      obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha1
      rw [hcl1] at hA hB
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · rw [hA, mem_singleton.1 hB] at hEq; exact hEq
      · rw [mem_singleton.1 hA, hB] at hEq; exact hEq.symm
      · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
    have hcol2 : k6Ofac k M2 = k6Ofac k N2 := by
      obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha2
      rw [hcl2] at hA hB
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · rw [hA, mem_singleton.1 hB] at hEq; exact hEq
      · rw [mem_singleton.1 hA, hB] at hEq; exact hEq.symm
      · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
    -- De kleuren k6Ofac k M1 en k6Ofac k M2 zijn verschillend (want een 1-factor op 6 punten heeft
    -- maar 3 randen, dus kan geen 4 verschillende randen {M1, N1, M2, N2} bevatten!):
    have hne_col : k6Ofac k M1 ≠ k6Ofac k M2 := by
      intro heq
      -- Alle 4 lijnen zijn verschillend (verschillende ankers a1 ≠ a2):
      have hM1M2 : M1 ≠ M2 := fun h => ha12 (Option.some.inj
        ((mem_filter.1 hM1cl).2.symm.trans (h ▸ (mem_filter.1 hM2cl).2)))
      have hM1N2 : M1 ≠ N2 := fun h => ha12 (Option.some.inj
        ((mem_filter.1 hM1cl).2.symm.trans (h ▸ (mem_filter.1 hN2cl).2)))
      have hN1M2 : N1 ≠ M2 := fun h => ha12 (Option.some.inj
        ((mem_filter.1 hN1cl).2.symm.trans (h ▸ (mem_filter.1 hM2cl).2)))
      have hN1N2 : N1 ≠ N2 := fun h => ha12 (Option.some.inj
        ((mem_filter.1 hN1cl).2.symm.trans (h ▸ (mem_filter.1 hN2cl).2)))
      have hd1 : Disjoint M1 M2 := by
        by_contra hnd; exact k6Ofac_proper k (h2 M1 hM1S) (h2 M2 hM2S) hM1M2 hnd heq
      have hd2 : Disjoint M1 N2 := by
        by_contra hnd; exact k6Ofac_proper k (h2 M1 hM1S) (h2 N2 hN2S) hM1N2 hnd (heq.trans hcol2)
      have hd3 : Disjoint N1 M2 := by
        by_contra hnd; exact k6Ofac_proper k (h2 N1 hN1S) (h2 M2 hM2S) hN1M2 hnd (hcol1.symm.trans heq)
      have hd4 : Disjoint N1 N2 := by
        by_contra hnd
        exact k6Ofac_proper k (h2 N1 hN1S) (h2 N2 hN2S) hN1N2 hnd (hcol1.symm.trans (heq.trans hcol2))
      have hU : (M1 ∪ N1 ∪ M2 ∪ N2).card = 8 := by
        rw [card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hd2, hd4⟩, hdisj2⟩),
          card_union_of_disjoint (disjoint_union_left.2 ⟨hd1, hd3⟩),
          card_union_of_disjoint hdisj1,
          h2 M1 hM1S, h2 N1 hN1S, h2 M2 hM2S, h2 N2 hN2S]
      have hle6 : (M1 ∪ N1 ∪ M2 ∪ N2).card ≤ 6 := (card_le_univ _).trans (by simp)
      omega
    -- C₆-duivenhokprincipe: vind een puntdisjunct paar (E1, E2) met E1 ∈ {M1, N1}, E2 ∈ {M2, N2}!
    have hex_pair : ∃ E1 ∈ ({M1, N1} : Finset (Finset (Fin 6))),
        ∃ E2 ∈ ({M2, N2} : Finset (Finset (Fin 6))), Disjoint E1 E2 := by
      rcases k6Ofac_c6_disj k (h2 M1 hM1S) (h2 N1 hN1S) (h2 M2 hM2S) (h2 N2 hN2S)
          hdisj1 hdisj2 hcol1 hcol2 hne_col with hd | hd | hd | hd
      · exact ⟨M1, mem_insert_self _ _, M2, mem_insert_self _ _, hd⟩
      · exact ⟨M1, mem_insert_self _ _, N2, mem_insert_of_mem (mem_singleton_self _), hd⟩
      · exact ⟨N1, mem_insert_of_mem (mem_singleton_self _), M2, mem_insert_self _ _, hd⟩
      · exact ⟨N1, mem_insert_of_mem (mem_singleton_self _), N2, mem_insert_of_mem (mem_singleton_self _), hd⟩
    obtain ⟨E1, hE1, E2, hE2, hEdisj⟩ := hex_pair
    have hE1anc : anc E1 = some a1 := by
      rcases mem_insert.1 hE1 with rfl | hE1
      · exact (mem_filter.1 hM1cl).2
      · rw [mem_singleton.1 hE1]; exact (mem_filter.1 hN1cl).2
    have hE2anc : anc E2 = some a2 := by
      rcases mem_insert.1 hE2 with rfl | hE2
      · exact (mem_filter.1 hM2cl).2
      · rw [mem_singleton.1 hE2]; exact (mem_filter.1 hN2cl).2
    -- Herkleur E1 en E2 naar kleur 5!
    refine ⟨fun M => if M = E1 ∨ M = E2 then 5 else (k6Ofac k M).castSucc, ?_⟩
    intro M hMS N hNS hne hconf hEq
    by_cases hM5 : M = E1 ∨ M = E2 <;> by_cases hN5 : N = E1 ∨ N = E2
    · rcases hM5 with rfl | rfl <;> rcases hN5 with rfl | rfl
      · exact hne rfl
      · rcases hconf with hnd | ⟨a, ha1', ha2'⟩
        · exact hnd hEdisj
        · exact ha12 (Option.some.inj (hE1anc.symm.trans (ha1'.trans (ha2'.symm.trans hE2anc))))
      · rcases hconf with hnd | ⟨a, ha2', ha1'⟩
        · exact hnd hEdisj.symm
        · exact ha12 (Option.some.inj (hE1anc.symm.trans (ha1'.trans (ha2'.symm.trans hE2anc))))
      · exact hne rfl
    · dsimp only at hEq; rw [ite_eq_left hM5, ite_eq_right hN5] at hEq
      exact (Fin.castSucc_lt_last _).ne hEq.symm
    · dsimp only at hEq; rw [ite_eq_right hM5, ite_eq_left hN5] at hEq
      exact (Fin.castSucc_lt_last _).ne hEq
    · dsimp only at hEq; rw [ite_eq_right hM5, ite_eq_right hN5] at hEq
      have hEq5 : k6Ofac k M = k6Ofac k N := Fin.castSucc_injective 5 hEq
      rcases hconf with hnd | ⟨a, haM, haN⟩
      · exact k6Ofac_proper k (h2 M hMS) (h2 N hNS) hne hnd hEq5
      · have habad := hbad_mem M hMS N hNS hne a haM haN hEq5
        rw [hbeq] at habad
        rcases mem_insert.1 habad with habad | habad
        · rw [habad] at haM haN
          have hMcl : M ∈ cls a1 := mem_filter.2 ⟨hMS, haM⟩
          have hNcl : N ∈ cls a1 := mem_filter.2 ⟨hNS, haN⟩
          rw [hcl1] at hMcl hNcl
          rcases mem_insert.1 hE1 with rfl | hE1
          · rcases mem_insert.1 hMcl with rfl | hMcl
            · exact hM5 (Or.inl rfl)
            · rcases mem_insert.1 hNcl with rfl | hNcl
              · exact hN5 (Or.inl rfl)
              · exact hne ((mem_singleton.1 hMcl).trans (mem_singleton.1 hNcl).symm)
          · rw [mem_singleton.1 hE1] at hM5 hN5
            rcases mem_insert.1 hMcl with rfl | hMcl
            · rcases mem_insert.1 hNcl with rfl | hNcl
              · exact hne rfl
              · exact hN5 (Or.inl (mem_singleton.1 hNcl))
            · exact hM5 (Or.inl (mem_singleton.1 hMcl))
        · rw [mem_singleton.1 habad] at haM haN
          have hMcl : M ∈ cls a2 := mem_filter.2 ⟨hMS, haM⟩
          have hNcl : N ∈ cls a2 := mem_filter.2 ⟨hNS, haN⟩
          rw [hcl2] at hMcl hNcl
          rcases mem_insert.1 hE2 with rfl | hE2
          · rcases mem_insert.1 hMcl with rfl | hMcl
            · exact hM5 (Or.inr rfl)
            · rcases mem_insert.1 hNcl with rfl | hNcl
              · exact hN5 (Or.inr rfl)
              · exact hne ((mem_singleton.1 hMcl).trans (mem_singleton.1 hNcl).symm)
          · rw [mem_singleton.1 hE2] at hM5 hN5
            rcases mem_insert.1 hMcl with rfl | hMcl
            · rcases mem_insert.1 hNcl with rfl | hNcl
              · exact hne rfl
              · exact hN5 (Or.inr (mem_singleton.1 hNcl))
            · exact hM5 (Or.inr (mem_singleton.1 hMcl))

/-! ## 3. Geval 2 & 3: Lijn van grootte 5 of 4 -/

theorem ls6_card5_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    {T : Finset (Fin 6)} (hTS : T ∈ S) (hT5 : T.card = 5) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N → c M ≠ c N := by
  classical
  have hrem1 : (univ \ T).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT5]
  obtain ⟨z, hzEq⟩ := card_eq_one.1 hrem1
  have hzT : z ∉ T := (mem_sdiff.1 (hzEq ▸ mem_singleton_self z)).2
  have hSsub : S ⊆ insert T (T.image (fun t => ({t, z} : Finset (Fin 6)))) := by
    intro M hM
    by_cases hMT : M = T
    · rw [hMT]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      have hneT : ∃ x ∈ M, x ∉ T := by
        by_contra hsub; push Not at hsub
        obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
        exact hMT (ls6_eq hS hM hTS huv huM hvM (hsub u huM) (hsub v hvM))
      obtain ⟨x, hxM, hxT⟩ := hneT
      have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_sdiff.2 ⟨mem_univ _, hxT⟩)
      rw [hxz] at hxM
      obtain ⟨t, htM, htz⟩ := exists_mem_ne (show 1 < M.card by have := hS.size_ge M hM; omega) z
      have htT : t ∈ T := by
        by_contra ht
        exact htz (mem_singleton.1 (hzEq ▸ mem_sdiff.2 ⟨mem_univ _, ht⟩))
      refine mem_image.2 ⟨t, htT, ?_⟩
      ext w; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact htM
        · exact hxM
      · intro hwM
        by_cases hwz : w = z
        · exact Or.inr hwz
        · left
          have hwT : w ∈ T := by
            by_contra hw'
            exact hwz (mem_singleton.1 (hzEq ▸ mem_sdiff.2 ⟨mem_univ _, hw'⟩))
          by_contra hwt
          exact hMT (ls6_eq hS hM hTS hwt hwM htM hwT htT)
  have hScard : S.card ≤ 6 := by
    calc S.card ≤ (insert T (T.image (fun t => ({t, z} : Finset (Fin 6))))).card := card_le_card hSsub
      _ ≤ 1 + (T.image (fun t => ({t, z} : Finset (Fin 6)))).card := by
        have := card_insert_le T (T.image (fun t => ({t, z} : Finset (Fin 6)))); omega
      _ ≤ 1 + T.card := by have := card_image_le (s := T) (f := fun t => ({t, z} : Finset (Fin 6))); omega
      _ = 6 := by omega
  let e := S.equivFin
  refine ⟨fun M => if h : M ∈ S then Fin.castLE hScard (e ⟨M, h⟩) else 0, ?_⟩
  intro M hM N hN hne hEq
  dsimp only at hEq; rw [dite_eq_left hM, dite_eq_left hN] at hEq
  have h1 := Fin.castLE_injective hScard hEq
  have h2 := e.injective h1
  exact hne (congrArg Subtype.val h2)

private def derang4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(1,0,3,2), (1,2,3,0), (1,3,0,2),
   (2,0,3,1), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,2,0,1), (3,2,1,0)]

private def tuple4Fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

set_option maxRecDepth 2048 in
private theorem derang4List_valid :
    ∀ p ∈ derang4List,
      (∀ i j : Fin 4, tuple4Fun p i = tuple4Fun p j → i = j) ∧
      (∀ i : Fin 4, tuple4Fun p i ≠ i) := by
  decide

private theorem fin4_derang_decide :
    ∀ f0 f1 f2 f3 : Fin 5,
      f0.val ≠ 0 → f1.val ≠ 1 → f2.val ≠ 2 → f3.val ≠ 3 →
      (f0 = f1 → f0.val = 4) → (f0 = f2 → f0.val = 4) → (f0 = f3 → f0.val = 4) →
      (f1 = f2 → f1.val = 4) → (f1 = f3 → f1.val = 4) → (f2 = f3 → f2.val = 4) →
      derang4List.any (fun p =>
        decide (f0.val ≠ p.1.val ∧ f1.val ≠ p.2.1.val ∧ f2.val ≠ p.2.2.1.val ∧ f3.val ≠ p.2.2.2.val)) = true := by
  decide

/-- Eindig derangement-lemma op `Fin 4`: voor elke partiële injectie `f : Fin 4 → Option (Fin 4)`
zonder vaste punten bestaat een derangement `π : Fin 4 → Fin 4` dat `f` overal mijdt. -/
private theorem fin4_derangement_avoiding
    (f : Fin 4 → Option (Fin 4))
    (hnofix : ∀ i : Fin 4, f i ≠ some i)
    (hinj : ∀ i j : Fin 4, f i = f j → f i ≠ none → i = j) :
    ∃ π : Fin 4 → Fin 4,
      (∀ i j : Fin 4, π i = π j → i = j) ∧
      (∀ i : Fin 4, π i ≠ i) ∧
      (∀ i : Fin 4, f i ≠ some (π i)) := by
  let enc (o : Option (Fin 4)) : Fin 5 := match o with | none => 4 | some j => j.castSucc
  have henc_ne : ∀ i : Fin 4, (enc (f i)).val ≠ i.val := by
    intro i; cases h : f i with
    | none => simp [enc]; omega
    | some j =>
      intro heq; apply hnofix i; rw [h]; congr 1; exact Fin.ext heq
  have henc_inj : ∀ i j : Fin 4, i ≠ j → enc (f i) = enc (f j) → (enc (f i)).val = 4 := by
    intro i j hij hEq
    cases hi : f i with
    | none => rfl
    | some a =>
      cases hj : f j with
      | none => simp [enc, hi, hj, Fin.ext_iff] at hEq; omega
      | some b =>
        simp [enc, hi, hj, Fin.ext_iff] at hEq
        have hab : a = b := Fin.ext hEq
        exact absurd (hinj i j (by rw [hi, hj, hab]) (by simp [hi])) hij
  have hany := fin4_derang_decide (enc (f 0)) (enc (f 1)) (enc (f 2)) (enc (f 3))
    (henc_ne 0) (henc_ne 1) (henc_ne 2) (henc_ne 3)
    (henc_inj 0 1 (by decide)) (henc_inj 0 2 (by decide)) (henc_inj 0 3 (by decide))
    (henc_inj 1 2 (by decide)) (henc_inj 1 3 (by decide)) (henc_inj 2 3 (by decide))
  obtain ⟨p, hp, hok⟩ := List.any_eq_true.1 hany
  rw [decide_eq_true_eq] at hok
  obtain ⟨hpi, hpnf⟩ := derang4List_valid p hp
  refine ⟨tuple4Fun p, hpi, hpnf, ?_⟩
  intro i hfi
  match i with
  | 0 => exact hok.1 (by simp [enc, hfi, tuple4Fun])
  | 1 => exact hok.2.1 (by simp [enc, hfi, tuple4Fun])
  | 2 => exact hok.2.2.1 (by simp [enc, hfi, tuple4Fun])
  | 3 => exact hok.2.2.2 (by simp [enc, hfi, tuple4Fun])

/-- Geval `|T| = 4` genormaliseerd met `T = {0, 1, 2, 3}` en `{4, 5} ∈ S` (2-lijn). -/
theorem sp6_quad_pair_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2, 3} : Finset (Fin 6)) ∈ S)
    (h45 : ({4, 5} : Finset (Fin 6)) ∈ S)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  -- Elke andere lijn in S is {i, 4} of {i, 5} voor i ∈ {0, 1, 2, 3}!
  have hclass : ∀ M ∈ S, M = {0, 1, 2, 3} ∨ M = {4, 5} ∨
      (∃ i : Fin 4, M = {Fin.castLE (by omega) i, 4} ∨ M = {Fin.castLE (by omega) i, 5}) := by
    intro M hM
    by_cases hMT : M = {0, 1, 2, 3}
    · exact Or.inl hMT
    by_cases hM45 : M = {4, 5}
    · exact Or.inr (Or.inl hM45)
    right; right
    have h4or5 : (4 : Fin 6) ∈ M ∨ (5 : Fin 6) ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {0, 1, 2, 3} := fun x hx => by
        fin_cases x <;> simp_all
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      exact hMT (ls6_eq hS hM hT huv huM hvM (hsub huM) (hsub hvM))
    have hnotboth : ¬ ((4 : Fin 6) ∈ M ∧ (5 : Fin 6) ∈ M) := fun ⟨h4, h5⟩ =>
      hM45 (ls6_eq hS hM h45 (by decide) h4 h5 (by decide) (by decide))
    have hT_hit : ∃ i : Fin 4, Fin.castLE (by omega) i ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {4, 5} := fun x hx => by
        fin_cases x
        · exact absurd hx (hno 0)
        · exact absurd hx (hno 1)
        · exact absurd hx (hno 2)
        · exact absurd hx (hno 3)
        · simp
        · simp
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      exact hM45 (ls6_eq hS hM h45 huv huM hvM (hsub huM) (hsub hvM))
    obtain ⟨i, hiM⟩ := hT_hit
    have hT_uniq : ∀ j : Fin 4, Fin.castLE (by omega) j ∈ M → j = i := by
      intro j hjM
      by_contra hji
      have hne : (Fin.castLE (by omega) j : Fin 6) ≠ Fin.castLE (by omega) i := fun h =>
        hji (Fin.castLE_injective _ h)
      have hjT : (Fin.castLE (by omega) j : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
        fin_cases j <;> decide
      have hiT : (Fin.castLE (by omega) i : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
        fin_cases i <;> decide
      exact hMT (ls6_eq hS hM hT hne hjM hiM hjT hiT)
    refine ⟨i, ?_⟩
    rcases h4or5 with h4M | h5M
    · left; ext x; constructor
      · intro hx
        by_cases hx4 : x = 4
        · rw [hx4]; exact mem_insert_of_mem (mem_singleton_self _)
        · have hx5 : x ≠ 5 := fun h => hnotboth ⟨h4M, h ▸ hx⟩
          have hxlt : x.val < 4 := by omega
          have hEq := hT_uniq ⟨x.val, hxlt⟩ (by simpa using hx)
          rw [← hEq]; exact mem_insert_self _ _
      · intro hx; rcases mem_insert.1 hx with rfl | hx
        · exact hiM
        · rw [mem_singleton.1 hx]; exact h4M
    · right; ext x; constructor
      · intro hx
        by_cases hx5 : x = 5
        · rw [hx5]; exact mem_insert_of_mem (mem_singleton_self _)
        · have hx4 : x ≠ 4 := fun h => hnotboth ⟨h ▸ hx, h5M⟩
          have hxlt : x.val < 4 := by omega
          have hEq := hT_uniq ⟨x.val, hxlt⟩ (by simpa using hx)
          rw [← hEq]; exact mem_insert_self _ _
      · intro hx; rcases mem_insert.1 hx with rfl | hx
        · exact hiM
        · rw [mem_singleton.1 hx]; exact h5M
  -- Alle 8 randen van K_{4,2} liggen in S:
  have hK42_mem : ∀ (i : Fin 4) (u : Fin 6), (u = 4 ∨ u = 5) →
      ({Fin.castLE (by omega) i, u} : Finset (Fin 6)) ∈ S := by
    intro i u hu
    have hne : (Fin.castLE (by omega) i : Fin 6) ≠ u := by
      rcases hu with rfl | rfl <;> fin_cases i <;> decide
    obtain ⟨M, hMS, hiM, huM⟩ := hS.covers _ _ hne
    rcases hclass M hMS with rfl | rfl | ⟨j, rfl | rfl⟩
    · rcases hu with rfl | rfl <;> simp at huM
    · fin_cases i <;> simp at hiM
    · have hu4 : u = 4 := by
        rcases hu with rfl | rfl
        · rfl
        · fin_cases j <;> simp at huM
      have hij : j = i := by
        rcases mem_insert.1 hiM with h | h
        · exact (Fin.castLE_injective _ h).symm
        · exfalso; rw [mem_singleton] at h; fin_cases i <;> simp at h
      subst hu4; subst hij; exact hMS
    · have hu5 : u = 5 := by
        rcases hu with rfl | rfl
        · fin_cases j <;> simp at huM
        · rfl
      have hij : j = i := by
        rcases mem_insert.1 hiM with h | h
        · exact (Fin.castLE_injective _ h).symm
        · exfalso; rw [mem_singleton] at h; fin_cases i <;> simp at h
      subst hu5; subst hij; exact hMS
  -- Definieer de partiële ankerpartner-functie f : Fin 4 → Option (Fin 4) voor {i, 4} ↔ {j, 5}:
  let e4 (i : Fin 4) : Finset (Fin 6) := {Fin.castLE (by omega) i, 4}
  let e5 (j : Fin 4) : Finset (Fin 6) := {Fin.castLE (by omega) j, 5}
  let f : Fin 4 → Option (Fin 4) := fun i =>
    if h : ∃ j : Fin 4, ∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k then
      some (Classical.choose h)
    else none
  have hf_spec : ∀ i j : Fin 4, (∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k) → f i = some j := by
    intro i j hex
    have hex' : ∃ j' : Fin 4, ∃ k, anc (e4 i) = some k ∧ anc (e5 j') = some k := ⟨j, hex⟩
    have hval : f i = some (Classical.choose hex') := by simp only [f, dite_eq_left hex']
    obtain ⟨k0, hk01, hk02⟩ := Classical.choose_spec hex'
    obtain ⟨k1, hk11, hk12⟩ := hex
    have hk : k0 = k1 := Option.some.inj (hk01.symm.trans hk11)
    subst hk
    have heq5 : e5 (Classical.choose hex') = e5 j := by
      by_contra hne
      have h3 : 3 ≤ (S.filter (fun M => anc M = some k0)).card := by
        have hne1 : e4 i ≠ e5 (Classical.choose hex') := by
          intro h; have : (4 : Fin 6) ∈ e5 (Classical.choose hex') := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.1 this with h4 | h4
          · have hlt := (Classical.choose hex').isLt; have := Fin.ext_iff.1 h4; simp at this; omega
          · exact absurd (mem_singleton.1 h4) (by decide)
        have hne2 : e4 i ≠ e5 j := by
          intro h; have : (4 : Fin 6) ∈ e5 j := h ▸ mem_insert_of_mem (mem_singleton_self _)
          fin_cases j <;> simp [e5] at this
        have hsub : ({e4 i, e5 (Classical.choose hex'), e5 j} : Finset (Finset (Fin 6))) ⊆
            S.filter (fun M => anc M = some k0) := by
          intro M hM
          rcases mem_insert.1 hM with rfl | hM
          · exact mem_filter.2 ⟨hK42_mem i 4 (Or.inl rfl), hk01⟩
          · rcases mem_insert.1 hM with rfl | hM
            · exact mem_filter.2 ⟨hK42_mem _ 5 (Or.inr rfl), hk02⟩
            · rw [mem_singleton.1 hM]; exact mem_filter.2 ⟨hK42_mem j 5 (Or.inr rfl), hk12⟩
        have hc3 : ({e4 i, e5 (Classical.choose hex'), e5 j} : Finset (Finset (Fin 6))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne]
        exact hc3 ▸ card_le_card hsub
      have := hanc_card k0; omega
    have hcj : Classical.choose hex' = j := by
      have hm : Fin.castLE (by omega) j ∈ e5 (Classical.choose hex') := heq5 ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h | h
      · exact (Fin.castLE_injective _ h).symm
      · exfalso; rw [mem_singleton] at h; fin_cases j <;> simp at h
    rw [hval, hcj]
  have hf_no_fix : ∀ i : Fin 4, f i ≠ some i := by
    intro i hfi
    have hex : ∃ j : Fin 4, ∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k := by
      by_contra hno; rw [show f i = none from by simp only [f, dite_eq_right hno]] at hfi
      simp at hfi
    have hci : Classical.choose hex = i := by
      have : some (Classical.choose hex) = some i := by simpa [f, dite_eq_left hex] using hfi
      exact Option.some.inj this
    obtain ⟨k, hk1, hk2⟩ := Classical.choose_spec hex
    rw [hci] at hk2
    have hne : e4 i ≠ e5 i := by
      intro h; have : (4 : Fin 6) ∈ e5 i := h ▸ mem_insert_of_mem (mem_singleton_self _)
      fin_cases i <;> simp [e5] at this
    have hd := hanc_disj (e4 i) (hK42_mem i 4 (Or.inl rfl)) (e5 i) (hK42_mem i 5 (Or.inr rfl)) hne k hk1 hk2
    exact disjoint_left.1 hd (mem_insert_self _ _) (mem_insert_self _ _)
  have hf_inj : ∀ i j : Fin 4, f i = f j → f i ≠ none → i = j := by
    intro i j hij hne
    have hexi : ∃ x : Fin 4, ∃ k, anc (e4 i) = some k ∧ anc (e5 x) = some k := by
      by_contra hno; exact hne (by simp only [f, dite_eq_right hno])
    have hexj : ∃ x : Fin 4, ∃ k, anc (e4 j) = some k ∧ anc (e5 x) = some k := by
      by_contra hno; rw [show f j = none from by simp only [f, dite_eq_right hno]] at hij
      exact hne hij
    have hcx : Classical.choose hexi = Classical.choose hexj := by
      simpa [f, dite_eq_left hexi, dite_eq_left hexj] using hij
    obtain ⟨k1, hk11, hk12⟩ := Classical.choose_spec hexi
    obtain ⟨k2, hk21, hk22⟩ := Classical.choose_spec hexj
    rw [← hcx] at hk22
    have hk : k1 = k2 := Option.some.inj (hk12.symm.trans hk22)
    subst hk
    by_contra hij_ne
    have hne4 : e4 i ≠ e4 j := by
      intro h; have hm : Fin.castLE (by omega) i ∈ e4 j := h ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · exact hij_ne (Fin.castLE_injective _ h')
      · rw [mem_singleton] at h'; fin_cases i <;> simp at h'
    have hd := hanc_disj (e4 i) (hK42_mem i 4 (Or.inl rfl)) (e4 j) (hK42_mem j 4 (Or.inl rfl)) hne4 k1 hk11 hk21
    exact disjoint_left.1 hd (mem_insert_of_mem (mem_singleton_self _))
      (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨π, hπ_inj, hπ_nofix, hπ_avoid⟩ := fin4_derangement_avoiding f hf_no_fix hf_inj
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.1 hπ_inj
  let eπ : Equiv.Perm (Fin 4) := Equiv.ofBijective π hπ_bij
  -- Kleuring: T → 4, {4,5} → 5, {i, 4} → i, {j, 5} → eπ.symm j!
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if M = {0, 1, 2, 3} then 4
    else if M = {4, 5} then 5
    else if h4 : ∃ i : Fin 4, M = e4 i then Fin.castLE (by omega) (Classical.choose h4)
    else if h5 : ∃ j : Fin 4, M = e5 j then Fin.castLE (by omega) (eπ.symm (Classical.choose h5))
    else 0
  have hcol_T : col {0, 1, 2, 3} = 4 := by simp [col]
  have hcol_45 : col {4, 5} = 5 := by
    simp only [col, ite_eq_right (by decide : ({4, 5} : Finset (Fin 6)) ≠ {0, 1, 2, 3}), ite_true]
  have hcol_e4 : ∀ i : Fin 4, col (e4 i) = Fin.castLE (by omega) i := by
    intro i
    have hneT : e4 i ≠ {0, 1, 2, 3} := by
      intro h; have : (4 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at this
    have hne45 : e4 i ≠ {4, 5} := by
      intro h; have : Fin.castLE (by omega) i ∈ ({4, 5} : Finset (Fin 6)) := h ▸ mem_insert_self _ _
      fin_cases i <;> simp at this
    have hex : ∃ i' : Fin 4, e4 i = e4 i' := ⟨i, rfl⟩
    have hc : Classical.choose hex = i := by
      have hm : Fin.castLE (by omega) i ∈ e4 (Classical.choose hex) := (Classical.choose_spec hex) ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · exact (Fin.castLE_injective _ h').symm
      · exfalso; rw [mem_singleton] at h'; fin_cases i <;> simp at h'
    simp only [col, ite_eq_right hneT, ite_eq_right hne45, dite_eq_left hex, hc]
  have hcol_e5 : ∀ j : Fin 4, col (e5 j) = Fin.castLE (by omega) (eπ.symm j) := by
    intro j
    have hneT : e5 j ≠ {0, 1, 2, 3} := by
      intro h; have : (5 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at this
    have hne45 : e5 j ≠ {4, 5} := by
      intro h; have : Fin.castLE (by omega) j ∈ ({4, 5} : Finset (Fin 6)) := h ▸ mem_insert_self _ _
      fin_cases j <;> simp at this
    have hne4 : ¬ ∃ i : Fin 4, e5 j = e4 i := by
      rintro ⟨i, h⟩; have : (4 : Fin 6) ∈ e5 j := h ▸ mem_insert_of_mem (mem_singleton_self _)
      fin_cases j <;> simp [e5] at this
    have hex : ∃ j' : Fin 4, e5 j = e5 j' := ⟨j, rfl⟩
    have hc : Classical.choose hex = j := by
      have hm : Fin.castLE (by omega) j ∈ e5 (Classical.choose hex) := (Classical.choose_spec hex) ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · exact (Fin.castLE_injective _ h').symm
      · exfalso; rw [mem_singleton] at h'; fin_cases j <;> simp at h'
    simp only [col, ite_eq_right hneT, ite_eq_right hne45, dite_eq_right hne4, dite_eq_left hex, hc]
  refine ⟨col, ?_⟩
  intro M hM N hN hne hconf hEq
  rcases hclass M hM with rfl | rfl | ⟨i, rfl | rfl⟩ <;>
    rcases hclass N hN with rfl | rfl | ⟨j, rfl | rfl⟩
  · exact hne rfl
  · rw [hcol_T, hcol_45] at hEq; exact absurd hEq (by decide)
  · rw [hcol_T, hcol_e4] at hEq; fin_cases j <;> simp at hEq
  · rw [hcol_T, hcol_e5] at hEq; have : (eπ.symm j).val < 4 := (eπ.symm j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_45, hcol_T] at hEq; exact absurd hEq (by decide)
  · exact hne rfl
  · rw [hcol_45, hcol_e4] at hEq; fin_cases j <;> simp at hEq
  · rw [hcol_45, hcol_e5] at hEq; have : (eπ.symm j).val < 4 := (eπ.symm j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e4, hcol_T] at hEq; fin_cases i <;> simp at hEq
  · rw [hcol_e4, hcol_45] at hEq; fin_cases i <;> simp at hEq
  · rw [hcol_e4, hcol_e4] at hEq
    exact hne (by rw [Fin.castLE_injective _ hEq])
  · rw [hcol_e4, hcol_e5] at hEq
    have hji : j = π i := by
      have h1 : i = eπ.symm j := Fin.castLE_injective _ hEq
      have h2 := congrArg eπ h1
      simpa [eπ] using h2.symm
    subst hji
    rcases hconf with hnd | hex
    · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hx1 with rfl | hx1
      · rcases mem_insert.1 hx2 with h1 | h1
        · exact hπ_nofix i (Fin.castLE_injective _ h1).symm
        · rw [mem_singleton] at h1; fin_cases i <;> simp at h1
      · rw [mem_singleton.1 hx1] at hx2
        rcases mem_insert.1 hx2 with h4 | h4
        · have hlt := (π i).isLt; have := Fin.ext_iff.1 h4; simp at this; omega
        · exact absurd (mem_singleton.1 h4) (by decide)
    · exact hπ_avoid i (hf_spec i (π i) hex)
  · rw [hcol_e5, hcol_T] at hEq; have : (eπ.symm i).val < 4 := (eπ.symm i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e5, hcol_45] at hEq; have : (eπ.symm i).val < 4 := (eπ.symm i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e5, hcol_e4] at hEq
    have hij : i = π j := by
      have h1 : eπ.symm i = j := Fin.castLE_injective _ hEq
      have h2 := congrArg eπ h1
      simpa [eπ] using h2
    subst hij
    rcases hconf with hnd | ⟨k, hk1, hk2⟩
    · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hx2 with rfl | hx2
      · rcases mem_insert.1 hx1 with h1 | h1
        · exact hπ_nofix j (Fin.castLE_injective _ h1).symm
        · rw [mem_singleton] at h1; fin_cases j <;> simp at h1
      · rw [mem_singleton.1 hx2] at hx1
        rcases mem_insert.1 hx1 with h4 | h4
        · have hlt := (π j).isLt; have := Fin.ext_iff.1 h4; simp at this; omega
        · exact absurd (mem_singleton.1 h4) (by decide)
    · exact hπ_avoid j (hf_spec j (π j) ⟨k, hk2, hk1⟩)
  · rw [hcol_e5, hcol_e5] at hEq
    have := eπ.symm.injective (Fin.castLE_injective _ hEq)
    exact hne (by rw [this])

private def k32ColsList : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1,2,0), (2,0,1), (3,2,0), (3,0,1), (2,0,3)]

private def tuple3Fun (p : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Fin 4
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2

private theorem k32ColsList_valid :
    ∀ p ∈ k32ColsList,
      (∀ i j : Fin 3, i ≠ j → tuple3Fun p i ≠ tuple3Fun p j) ∧
      (∀ i : Fin 3, (Fin.castLE (by omega) i : Fin 4) ≠ tuple3Fun p i) := by
  decide

private theorem k32_decide :
    ∀ f0 f1 f2 : Fin 4,
      f0.val ≠ 0 → f1.val ≠ 1 → f2.val ≠ 2 →
      (f0 = f1 → f0.val = 3) → (f0 = f2 → f0.val = 3) → (f1 = f2 → f1.val = 3) →
      k32ColsList.any (fun p =>
        decide (
          (∀ h : f0.val < 3, (0 : Fin 4) ≠ tuple3Fun p ⟨f0.val, h⟩) ∧
          (∀ h : f1.val < 3, (1 : Fin 4) ≠ tuple3Fun p ⟨f1.val, h⟩) ∧
          (∀ h : f2.val < 3, (2 : Fin 4) ≠ tuple3Fun p ⟨f2.val, h⟩))) = true := by
  decide

/-- Eindig 4-kleuringslemma voor `K_{3,2}`: voor elke partiële injectie `f : Fin 3 → Option (Fin 3)`
zonder vaste punten bestaat een geldige 4-kleuring van `{0,1,2} × {0,1}` die `f` mijdt. -/
private theorem k32_four_color_avoiding
    (f : Fin 3 → Option (Fin 3))
    (hnofix : ∀ i : Fin 3, f i ≠ some i)
    (hinj : ∀ i j : Fin 3, f i = f j → f i ≠ none → i = j) :
    ∃ c0 c1 : Fin 3 → Fin 4,
      (∀ i j : Fin 3, i ≠ j → c0 i ≠ c0 j) ∧
      (∀ i j : Fin 3, i ≠ j → c1 i ≠ c1 j) ∧
      (∀ i : Fin 3, c0 i ≠ c1 i) ∧
      (∀ i j : Fin 3, f i = some j → c0 i ≠ c1 j) := by
  let enc (o : Option (Fin 3)) : Fin 4 := match o with | none => 3 | some j => j.castSucc
  have henc_ne : ∀ i : Fin 3, (enc (f i)).val ≠ i.val := by
    intro i; cases h : f i with
    | none => simp [enc]; omega
    | some j => intro heq; apply hnofix i; rw [h]; congr 1; exact Fin.ext heq
  have henc_inj : ∀ i j : Fin 3, i ≠ j → enc (f i) = enc (f j) → (enc (f i)).val = 3 := by
    intro i j hij hEq
    cases hi : f i with
    | none => rfl
    | some a =>
      cases hj : f j with
      | none => simp [enc, hi, hj, Fin.ext_iff] at hEq; omega
      | some b =>
        simp [enc, hi, hj, Fin.ext_iff] at hEq
        exact absurd (hinj i j (by rw [hi, hj, Fin.ext hEq]) (by simp [hi])) hij
  have hany := k32_decide (enc (f 0)) (enc (f 1)) (enc (f 2))
    (henc_ne 0) (henc_ne 1) (henc_ne 2)
    (henc_inj 0 1 (by decide)) (henc_inj 0 2 (by decide)) (henc_inj 1 2 (by decide))
  obtain ⟨p, hp, hok⟩ := List.any_eq_true.1 hany
  rw [decide_eq_true_eq] at hok
  obtain ⟨hpi, hdiag⟩ := k32ColsList_valid p hp
  refine ⟨fun i => Fin.castLE (by omega) i, tuple3Fun p,
    fun i j hij h => hij (Fin.castLE_injective _ h), hpi, hdiag, ?_⟩
  intro i j hfi
  match i with
  | 0 =>
    have hlt : (enc (f 0)).val < 3 := by simp [enc, hfi]
    have hval : (⟨(enc (f 0)).val, hlt⟩ : Fin 3) = j := by apply Fin.ext; simp [enc, hfi]
    simpa [hval] using hok.1 hlt
  | 1 =>
    have hlt : (enc (f 1)).val < 3 := by simp [enc, hfi]
    have hval : (⟨(enc (f 1)).val, hlt⟩ : Fin 3) = j := by apply Fin.ext; simp [enc, hfi]
    simpa [hval] using hok.2.1 hlt
  | 2 =>
    have hlt : (enc (f 2)).val < 3 := by simp [enc, hfi]
    have hval : (⟨(enc (f 2)).val, hlt⟩ : Fin 3) = j := by apply Fin.ext; simp [enc, hfi]
    simpa [hval] using hok.2.2 hlt

/-- Geval `|T| = 4` genormaliseerd met `T = {0, 1, 2, 3}` en `{0, 4, 5} ∈ S` (3-lijn). -/
theorem sp6_quad_triple_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2, 3} : Finset (Fin 6)) ∈ S)
    (h045 : ({0, 4, 5} : Finset (Fin 6)) ∈ S)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  let to6 (i : Fin 3) : Fin 6 := ⟨i.val + 1, by omega⟩
  let e4 (i : Fin 3) : Finset (Fin 6) := {to6 i, 4}
  let e5 (j : Fin 3) : Finset (Fin 6) := {to6 j, 5}
  have hclass : ∀ M ∈ S, M = {0, 1, 2, 3} ∨ M = {0, 4, 5} ∨
      (∃ i : Fin 3, M = e4 i ∨ M = e5 i) := by
    intro M hM
    by_cases hMT : M = {0, 1, 2, 3}; · exact Or.inl hMT
    by_cases hM045 : M = {0, 4, 5}; · exact Or.inr (Or.inl hM045)
    right; right
    have h4or5 : (4 : Fin 6) ∈ M ∨ (5 : Fin 6) ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {0, 1, 2, 3} := fun x hx => by fin_cases x <;> simp_all
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      exact hMT (ls6_eq hS hM hT huv huM hvM (hsub huM) (hsub hvM))
    have hnotboth : ¬ ((4 : Fin 6) ∈ M ∧ (5 : Fin 6) ∈ M) := fun ⟨h4, h5⟩ =>
      hM045 (ls6_eq hS hM h045 (by decide) h4 h5 (by decide) (by decide))
    have hnot0 : (0 : Fin 6) ∉ M := fun h0M => by
      rcases h4or5 with h4M | h5M
      · exact hM045 (ls6_eq hS hM h045 (by decide) h0M h4M (by decide) (by decide))
      · exact hM045 (ls6_eq hS hM h045 (by decide) h0M h5M (by decide) (by decide))
    have hhit : ∃ i : Fin 3, to6 i ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {4, 5} := fun x hx => by
        fin_cases x
        · exact absurd hx hnot0
        · exact absurd hx (hno 0)
        · exact absurd hx (hno 1)
        · exact absurd hx (hno 2)
        · simp
        · simp
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      have hsub2 : ({u, v} : Finset (Fin 6)) ⊆ {4, 5} := by
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hsub huM
        · rw [mem_singleton.1 hz]; exact hsub hvM
      have heq : ({u, v} : Finset (Fin 6)) = {4, 5} :=
        eq_of_subset_of_card_le hsub2 (by rw [card_pair huv, card_pair (by decide)])
      have h4M : (4 : Fin 6) ∈ M := by
        have := heq ▸ mem_insert_self (4 : Fin 6) {5}
        rcases mem_insert.1 this with h | h
        · exact h ▸ huM
        · rw [mem_singleton.1 h]; exact hvM
      have h5M : (5 : Fin 6) ∈ M := by
        have := heq ▸ mem_insert_of_mem (mem_singleton_self (5 : Fin 6))
        rcases mem_insert.1 this with h | h
        · exact h ▸ huM
        · rw [mem_singleton.1 h]; exact hvM
      exact hnotboth ⟨h4M, h5M⟩
    obtain ⟨i, hiM⟩ := hhit
    have huniq : ∀ j : Fin 3, to6 j ∈ M → j = i := by
      intro j hjM; by_contra hji
      have hne : to6 j ≠ to6 i := fun h => hji (by apply Fin.ext; simp [to6, Fin.ext_iff] at h; omega)
      have hjT : to6 j ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by fin_cases j <;> decide
      have hiT : to6 i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by fin_cases i <;> decide
      exact hMT (ls6_eq hS hM hT hne hjM hiM hjT hiT)
    refine ⟨i, ?_⟩
    rcases h4or5 with h4M | h5M
    · left; ext x; constructor
      · intro hx
        by_cases hx4 : x = 4
        · rw [hx4]; exact mem_insert_of_mem (mem_singleton_self _)
        · have hx5 : x ≠ 5 := fun h => hnotboth ⟨h4M, h ▸ hx⟩
          have hx0 : x ≠ 0 := fun h => hnot0 (h ▸ hx)
          have hEq := huniq ⟨x.val - 1, by omega⟩ (by
            have : to6 ⟨x.val - 1, by omega⟩ = x := by apply Fin.ext; dsimp [to6]; omega
            rwa [this])
          rw [← hEq]; convert mem_insert_self (to6 ⟨x.val - 1, by omega⟩) {4} using 1
          apply Fin.ext; dsimp [to6]; omega
      · intro hx; rcases mem_insert.1 hx with rfl | hx
        · exact hiM
        · rw [mem_singleton.1 hx]; exact h4M
    · right; ext x; constructor
      · intro hx
        by_cases hx5 : x = 5
        · rw [hx5]; exact mem_insert_of_mem (mem_singleton_self _)
        · have hx4 : x ≠ 4 := fun h => hnotboth ⟨h ▸ hx, h5M⟩
          have hx0 : x ≠ 0 := fun h => hnot0 (h ▸ hx)
          have hEq := huniq ⟨x.val - 1, by omega⟩ (by
            have : to6 ⟨x.val - 1, by omega⟩ = x := by apply Fin.ext; dsimp [to6]; omega
            rwa [this])
          rw [← hEq]; convert mem_insert_self (to6 ⟨x.val - 1, by omega⟩) {5} using 1
          apply Fin.ext; dsimp [to6]; omega
      · intro hx; rcases mem_insert.1 hx with rfl | hx
        · exact hiM
        · rw [mem_singleton.1 hx]; exact h5M
  have hK32_mem : ∀ (i : Fin 3) (u : Fin 6), (u = 4 ∨ u = 5) → ({to6 i, u} : Finset (Fin 6)) ∈ S := by
    intro i u hu
    have hne : to6 i ≠ u := by rcases hu with rfl | rfl <;> fin_cases i <;> decide
    obtain ⟨M, hMS, hiM, huM⟩ := hS.covers _ _ hne
    rcases hclass M hMS with rfl | rfl | ⟨j, rfl | rfl⟩
    · rcases hu with rfl | rfl <;> simp at huM
    · fin_cases i <;> simp [to6] at hiM
    · have hu4 : u = 4 := by
        rcases hu with rfl | rfl
        · rfl
        · exfalso; fin_cases j <;> simp [e4, to6, Fin.ext_iff] at huM
      have hij : j = i := by
        rcases mem_insert.1 hiM with h | h
        · apply Fin.ext; simp [to6, Fin.ext_iff] at h; omega
        · exfalso; rw [mem_singleton] at h; fin_cases i <;> simp [to6, Fin.ext_iff] at h
      subst hu4; subst hij; exact hMS
    · have hu5 : u = 5 := by
        rcases hu with rfl | rfl
        · exfalso; fin_cases j <;> simp [e5, to6, Fin.ext_iff] at huM
        · rfl
      have hij : j = i := by
        rcases mem_insert.1 hiM with h | h
        · apply Fin.ext; simp [to6, Fin.ext_iff] at h; omega
        · exfalso; rw [mem_singleton] at h; fin_cases i <;> simp [to6, Fin.ext_iff] at h
      subst hu5; subst hij; exact hMS
  let f : Fin 3 → Option (Fin 3) := fun i =>
    if h : ∃ j : Fin 3, ∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k then
      some (Classical.choose h)
    else none
  have hf_spec : ∀ i j : Fin 3, (∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k) → f i = some j := by
    intro i j hex
    have hex' : ∃ j' : Fin 3, ∃ k, anc (e4 i) = some k ∧ anc (e5 j') = some k := ⟨j, hex⟩
    have hval : f i = some (Classical.choose hex') := by simp only [f, dite_eq_left hex']
    obtain ⟨k0, hk01, hk02⟩ := Classical.choose_spec hex'
    obtain ⟨k1, hk11, hk12⟩ := hex
    have hk : k0 = k1 := Option.some.inj (hk01.symm.trans hk11); subst hk
    have heq5 : e5 (Classical.choose hex') = e5 j := by
      by_contra hne
      have hne1 : e4 i ≠ e5 (Classical.choose hex') := by
        intro h; have : (4 : Fin 6) ∈ e5 (Classical.choose hex') := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h4 | h4
        · have hlt := (Classical.choose hex').isLt; have := Fin.ext_iff.1 h4; dsimp [to6] at this; omega
        · exact absurd (mem_singleton.1 h4) (by decide)
      have hne2 : e4 i ≠ e5 j := by
        intro h; have : (4 : Fin 6) ∈ e5 j := h ▸ mem_insert_of_mem (mem_singleton_self _)
        fin_cases j <;> simp [e5, to6, Fin.ext_iff] at this
      have h3 : 3 ≤ (S.filter (fun M => anc M = some k0)).card := by
        have hsub : ({e4 i, e5 (Classical.choose hex'), e5 j} : Finset (Finset (Fin 6))) ⊆
            S.filter (fun M => anc M = some k0) := by
          intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact mem_filter.2 ⟨hK32_mem i 4 (Or.inl rfl), hk01⟩
          · rcases mem_insert.1 hM with rfl | hM
            · exact mem_filter.2 ⟨hK32_mem _ 5 (Or.inr rfl), hk02⟩
            · rw [mem_singleton.1 hM]; exact mem_filter.2 ⟨hK32_mem j 5 (Or.inr rfl), hk12⟩
        have hc3 : ({e4 i, e5 (Classical.choose hex'), e5 j} : Finset (Finset (Fin 6))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne]
        exact hc3 ▸ card_le_card hsub
      have := hanc_card k0; omega
    have hcj : Classical.choose hex' = j := by
      have hm : to6 j ∈ e5 (Classical.choose hex') := heq5 ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h | h
      · apply Fin.ext; simp [to6, Fin.ext_iff] at h; omega
      · exfalso; rw [mem_singleton] at h; fin_cases j <;> simp [to6, Fin.ext_iff] at h
    rw [hval, hcj]
  have hf_no_fix : ∀ i : Fin 3, f i ≠ some i := by
    intro i hfi
    have hex : ∃ j : Fin 3, ∃ k, anc (e4 i) = some k ∧ anc (e5 j) = some k := by
      by_contra hno; rw [show f i = none from by simp only [f, dite_eq_right hno]] at hfi
      simp at hfi
    have hci : Classical.choose hex = i :=
      Option.some.inj (by simpa [f, dite_eq_left hex] using hfi)
    obtain ⟨k, hk1, hk2⟩ := Classical.choose_spec hex; rw [hci] at hk2
    have hne : e4 i ≠ e5 i := by
      intro h; have : (4 : Fin 6) ∈ e5 i := h ▸ mem_insert_of_mem (mem_singleton_self _)
      fin_cases i <;> simp [e5, to6] at this
    exact disjoint_left.1
      (hanc_disj (e4 i) (hK32_mem i 4 (Or.inl rfl)) (e5 i) (hK32_mem i 5 (Or.inr rfl)) hne k hk1 hk2)
      (mem_insert_self _ _) (mem_insert_self _ _)
  have hf_inj : ∀ i j : Fin 3, f i = f j → f i ≠ none → i = j := by
    intro i j hij hne
    have hexi : ∃ x : Fin 3, ∃ k, anc (e4 i) = some k ∧ anc (e5 x) = some k := by
      by_contra hno; exact hne (by simp only [f, dite_eq_right hno])
    have hexj : ∃ x : Fin 3, ∃ k, anc (e4 j) = some k ∧ anc (e5 x) = some k := by
      by_contra hno; rw [show f j = none from by simp only [f, dite_eq_right hno]] at hij; exact hne hij
    have hcx : Classical.choose hexi = Classical.choose hexj := by
      simpa [f, dite_eq_left hexi, dite_eq_left hexj] using hij
    obtain ⟨k1, hk11, hk12⟩ := Classical.choose_spec hexi
    obtain ⟨k2, hk21, hk22⟩ := Classical.choose_spec hexj
    rw [← hcx] at hk22
    have hk : k1 = k2 := Option.some.inj (hk12.symm.trans hk22); subst hk
    by_contra hij_ne
    have hne4 : e4 i ≠ e4 j := by
      intro h; have hm : to6 i ∈ e4 j := h ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · exact hij_ne (by apply Fin.ext; simp [to6, Fin.ext_iff] at h'; omega)
      · rw [mem_singleton] at h'; fin_cases i <;> simp [to6] at h'
    exact disjoint_left.1
      (hanc_disj (e4 i) (hK32_mem i 4 (Or.inl rfl)) (e4 j) (hK32_mem j 4 (Or.inl rfl)) hne4 k1 hk11 hk21)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨c0, c1, hc0, hc1, hdiag, havoid⟩ := k32_four_color_avoiding f hf_no_fix hf_inj
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if M = {0, 1, 2, 3} then 4
    else if M = {0, 4, 5} then 5
    else if h4 : ∃ i : Fin 3, M = e4 i then Fin.castLE (by omega) (c0 (Classical.choose h4))
    else if h5 : ∃ j : Fin 3, M = e5 j then Fin.castLE (by omega) (c1 (Classical.choose h5))
    else 0
  have hcol_T : col {0, 1, 2, 3} = 4 := by simp [col]
  have hcol_045 : col {0, 4, 5} = 5 := by
    simp only [col, ite_eq_right (by decide : ({0, 4, 5} : Finset (Fin 6)) ≠ {0, 1, 2, 3}), ite_true]
  have hcol_e4 : ∀ i : Fin 3, col (e4 i) = Fin.castLE (by omega) (c0 i) := by
    intro i
    have hneT : e4 i ≠ {0, 1, 2, 3} := by
      intro h; have : (4 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at this
    have hne0 : e4 i ≠ {0, 4, 5} := by
      intro h; have : to6 i ∈ ({0, 4, 5} : Finset (Fin 6)) := h ▸ mem_insert_self _ _
      fin_cases i <;> simp [to6] at this
    have hex : ∃ i' : Fin 3, e4 i = e4 i' := ⟨i, rfl⟩
    have hc : Classical.choose hex = i := by
      have hm : to6 i ∈ e4 (Classical.choose hex) := (Classical.choose_spec hex) ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · apply Fin.ext; simp [to6, Fin.ext_iff] at h'; omega
      · exfalso; rw [mem_singleton] at h'; fin_cases i <;> simp [to6] at h'
    simp only [col, ite_eq_right hneT, ite_eq_right hne0, dite_eq_left hex, hc]
  have hcol_e5 : ∀ j : Fin 3, col (e5 j) = Fin.castLE (by omega) (c1 j) := by
    intro j
    have hneT : e5 j ≠ {0, 1, 2, 3} := by
      intro h; have : (5 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at this
    have hne0 : e5 j ≠ {0, 4, 5} := by
      intro h; have : to6 j ∈ ({0, 4, 5} : Finset (Fin 6)) := h ▸ mem_insert_self _ _
      fin_cases j <;> simp [to6] at this
    have hne4 : ¬ ∃ i : Fin 3, e5 j = e4 i := by
      rintro ⟨i, h⟩; have : (4 : Fin 6) ∈ e5 j := h ▸ mem_insert_of_mem (mem_singleton_self _)
      fin_cases j <;> simp [e5, to6] at this
    have hex : ∃ j' : Fin 3, e5 j = e5 j' := ⟨j, rfl⟩
    have hc : Classical.choose hex = j := by
      have hm : to6 j ∈ e5 (Classical.choose hex) := (Classical.choose_spec hex) ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h' | h'
      · apply Fin.ext; simp [to6, Fin.ext_iff] at h'; omega
      · exfalso; rw [mem_singleton] at h'; fin_cases j <;> simp [to6] at h'
    simp only [col, ite_eq_right hneT, ite_eq_right hne0, dite_eq_right hne4, dite_eq_left hex, hc]
  refine ⟨col, ?_⟩
  intro M hM N hN hne hconf hEq
  rcases hclass M hM with rfl | rfl | ⟨i, rfl | rfl⟩ <;>
    rcases hclass N hN with rfl | rfl | ⟨j, rfl | rfl⟩
  · exact hne rfl
  · rw [hcol_T, hcol_045] at hEq; exact absurd hEq (by decide)
  · rw [hcol_T, hcol_e4] at hEq; have := (c0 j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_T, hcol_e5] at hEq; have := (c1 j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_045, hcol_T] at hEq; exact absurd hEq (by decide)
  · exact hne rfl
  · rw [hcol_045, hcol_e4] at hEq; have := (c0 j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_045, hcol_e5] at hEq; have := (c1 j).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e4, hcol_T] at hEq; have := (c0 i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e4, hcol_045] at hEq; have := (c0 i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e4, hcol_e4] at hEq
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact hc0 i j hij (Fin.castLE_injective _ hEq)
  · rw [hcol_e4, hcol_e5] at hEq
    have h4eq : c0 i = c1 j := Fin.castLE_injective _ hEq
    rcases hconf with hnd | hex
    · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hx1 with rfl | hx1
      · rcases mem_insert.1 hx2 with h1 | h1
        · have hij : i = j := by apply Fin.ext; simp [to6, Fin.ext_iff] at h1; omega
          subst hij; exact hdiag i h4eq
        · rw [mem_singleton] at h1; fin_cases i <;> simp [to6] at h1
      · rw [mem_singleton.1 hx1] at hx2; fin_cases j <;> simp [e5, to6] at hx2
    · exact havoid i j (hf_spec i j hex) h4eq
  · rw [hcol_e5, hcol_T] at hEq; have := (c1 i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e5, hcol_045] at hEq; have := (c1 i).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_e5, hcol_e4] at hEq
    have h4eq : c0 j = c1 i := (Fin.castLE_injective _ hEq).symm
    rcases hconf with hnd | ⟨k, hk1, hk2⟩
    · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hx2 with rfl | hx2
      · rcases mem_insert.1 hx1 with h1 | h1
        · have hij : j = i := by apply Fin.ext; simp [to6, Fin.ext_iff] at h1; omega
          subst hij; exact hdiag j h4eq
        · rw [mem_singleton] at h1; fin_cases j <;> simp [to6] at h1
      · rw [mem_singleton.1 hx2] at hx1; fin_cases i <;> simp [e5, to6] at hx1
    · exact havoid j i (hf_spec j i ⟨k, hk2, hk1⟩) h4eq
  · rw [hcol_e5, hcol_e5] at hEq
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact hc1 i j hij (Fin.castLE_injective _ hEq)

/-! ## 4. Geval 4: max |M| = 3 (5 ruimten: disjuncte 3-lijn, unieke 3-lijn, en 2/3/4 snijdende 3-lijnen) -/

/-- `C₆`-duivenhokprincipe voor `K_{3,3}` (`Even` vs `Odd`): twee conflicterende paren in
verschillende kleurklassen van een 3-kleuring van `K_{3,3}` bevatten altijd een disjunct paar. -/
private theorem k33_c6_disj :
    ∀ sgn : Bool,
    ∀ t1 z1 t1' z1' t2 z2 t2' z2' : Fin 3,
      t1 ≠ t1' → z1 ≠ z1' → t2 ≠ t2' → z2 ≠ z2' →
      (if sgn then t1 + z1 else z1 - t1) = (if sgn then t1' + z1' else z1' - t1') →
      (if sgn then t2 + z2 else z2 - t2) = (if sgn then t2' + z2' else z2' - t2') →
      (if sgn then t1 + z1 else z1 - t1) ≠ (if sgn then t2 + z2 else z2 - t2) →
      (t1 ≠ t2 ∧ z1 ≠ z2) ∨ (t1 ≠ t2' ∧ z1 ≠ z2') ∨
      (t1' ≠ t2 ∧ z1' ≠ z2) ∨ (t1' ≠ t2' ∧ z1' ≠ z2') := by
  decide

/-- Geval 4A (`sp6[2]`): twee disjuncte 3-lijnen `T = {0,1,2}` en `Z = {3,4,5}`. -/
theorem sp6_two_disj_triples_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (hZ : ({3, 4, 5} : Finset (Fin 6)) ∈ S)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  let toT (t : Fin 3) : Fin 6 := Fin.castLE (by omega) t
  let toZ (z : Fin 3) : Fin 6 := ⟨z.val + 3, by omega⟩
  let eK (t z : Fin 3) : Finset (Fin 6) := {toT t, toZ z}
  have hclass : ∀ M ∈ S, M = {0, 1, 2} ∨ M = {3, 4, 5} ∨ ∃ t z : Fin 3, M = eK t z := by
    intro M hM
    by_cases hMT : M = {0, 1, 2}; · exact Or.inl hMT
    by_cases hMZ : M = {3, 4, 5}; · exact Or.inr (Or.inl hMZ)
    right; right
    have hThit : ∃ t : Fin 3, toT t ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {3, 4, 5} := fun x hx => by
        fin_cases x
        · exact absurd hx (hno 0)
        · exact absurd hx (hno 1)
        · exact absurd hx (hno 2)
        · simp
        · simp
        · simp
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      exact hMZ (ls6_eq hS hM hZ huv huM hvM (hsub huM) (hsub hvM))
    have hZhit : ∃ z : Fin 3, toZ z ∈ M := by
      by_contra hno; push Not at hno
      have hsub : M ⊆ {0, 1, 2} := fun x hx => by
        fin_cases x
        · simp
        · simp
        · simp
        · exact absurd hx (hno 0)
        · exact absurd hx (hno 1)
        · exact absurd hx (hno 2)
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
      exact hMT (ls6_eq hS hM hT huv huM hvM (hsub huM) (hsub hvM))
    obtain ⟨t, htM⟩ := hThit
    obtain ⟨z, hzM⟩ := hZhit
    refine ⟨t, z, ?_⟩
    ext x; simp only [eK, mem_insert, mem_singleton]; constructor
    · intro hx
      by_cases hxlt : x.val < 3
      · left
        have hxT : x ∈ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases x <;> simp_all
        have htT : toT t ∈ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases t <;> decide
        by_contra hne
        exact hMT (ls6_eq hS hM hT hne hx htM hxT htT)
      · right
        have hxZ : x ∈ ({3, 4, 5} : Finset (Fin 6)) := by fin_cases x <;> simp_all
        have hzZ : toZ z ∈ ({3, 4, 5} : Finset (Fin 6)) := by fin_cases z <;> decide
        by_contra hne
        exact hMZ (ls6_eq hS hM hZ hne hx hzM hxZ hzZ)
    · rintro (rfl | rfl)
      · exact htM
      · exact hzM
  -- Even (true: t + z) en Odd (false: z - t) op K_{3,3}:
  let col3 (sgn : Bool) (t z : Fin 3) : Fin 3 := if sgn then t + z else z - t
  have hcol3_prop : ∀ sgn t1 z1 t2 z2, (t1 = t2 → z1 ≠ z2) → (z1 = z2 → t1 ≠ t2) →
      (t1 = t2 ∨ z1 = z2) → col3 sgn t1 z1 ≠ col3 sgn t2 z2 := by decide
  have hcol3_excl : ∀ t1 z1 t2 z2 : Fin 3, t1 ≠ t2 → z1 ≠ z2 →
      ¬ (col3 true t1 z1 = col3 true t2 z2 ∧ col3 false t1 z1 = col3 false t2 z2) := by decide
  let K33 : Finset (Finset (Fin 6)) := S.filter (fun M => M ≠ {0, 1, 2} ∧ M ≠ {3, 4, 5})
  have hK33_card : K33.card ≤ 9 := by
    have hsub : K33 ⊆ ((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3))).image (fun p => eK p.1 p.2) := by
      intro M hM
      obtain ⟨hMS, hMT, hMZ⟩ := mem_filter.1 hM
      rcases hclass M hMS with rfl | rfl | ⟨t, z, rfl⟩
      · exact absurd rfl hMT
      · exact absurd rfl hMZ
      · exact mem_image.2 ⟨(t, z), mem_product.2 ⟨mem_univ _, mem_univ _⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  -- Ankerklassen met 2 lijnen binnen K33: hoogstens 4 klassen (9 / 2 = 4)!
  let cls (a : Fin 6) : Finset (Finset (Fin 6)) := K33.filter (fun M => anc M = some a)
  let P : Finset (Fin 6) := univ.filter (fun a => (cls a).card = 2)
  have hPle4 : P.card ≤ 4 := by
    have hdisj_cls : (P : Set (Fin 6)).PairwiseDisjoint cls := by
      intro a _ b _ hab
      rw [Function.onFun, disjoint_left]; intro M hMa hMb
      exact hab (Option.some.inj ((mem_filter.1 hMa).2.symm.trans (mem_filter.1 hMb).2))
    have hbi : P.biUnion cls ⊆ K33 := by
      intro M hM; obtain ⟨a, _, hMa⟩ := mem_biUnion.1 hM; exact (mem_filter.1 hMa).1
    have hsum : (P.biUnion cls).card = 2 * P.card := by
      rw [card_biUnion hdisj_cls, sum_congr rfl (fun a ha => (mem_filter.1 ha).2), sum_const]
      change P.card * 2 = 2 * P.card; omega
    have := (card_le_card hbi).trans hK33_card; omega
  have heK_inj : ∀ t1 z1 t2 z2 : Fin 3, eK t1 z1 = eK t2 z2 → t1 = t2 ∧ z1 = z2 := by decide
  let colK (sgn : Bool) (M : Finset (Fin 6)) : Fin 3 :=
    if h : ∃ p : Fin 3 × Fin 3, M = eK p.1 p.2 then col3 sgn (Classical.choose h).1 (Classical.choose h).2 else 0
  have hcolK_eK : ∀ sgn t z, colK sgn (eK t z) = col3 sgn t z := by
    intro sgn t z
    have hex : ∃ p : Fin 3 × Fin 3, eK t z = eK p.1 p.2 := ⟨(t, z), rfl⟩
    obtain ⟨h1, h2⟩ := heK_inj t z (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex)
    simp only [colK, dite_eq_left hex, ← h1, ← h2]
  let bad (sgn : Bool) : Finset (Fin 6) :=
    P.filter (fun a => ∃ M ∈ cls a, ∃ N ∈ cls a, M ≠ N ∧ colK sgn M = colK sgn N)
  have hbad_disj : Disjoint (bad true) (bad false) := by
    rw [disjoint_left]; intro a ht hf
    have hcard2 : (cls a).card = 2 := (mem_filter.1 (mem_filter.1 ht).1).2
    obtain ⟨M, N, hMN, hcl⟩ := card_eq_two.1 hcard2
    have hMcl : M ∈ cls a := hcl ▸ mem_insert_self _ _
    have hNcl : N ∈ cls a := hcl ▸ mem_insert_of_mem (mem_singleton_self _)
    have hMK : M ∈ K33 := (mem_filter.1 hMcl).1
    have hNK : N ∈ K33 := (mem_filter.1 hNcl).1
    have hMS : M ∈ S := (mem_filter.1 hMK).1
    have hNS : N ∈ S := (mem_filter.1 hNK).1
    have hMt : M ≠ {0, 1, 2} ∧ M ≠ {3, 4, 5} := (mem_filter.1 hMK).2
    have hNt : N ≠ {0, 1, 2} ∧ N ≠ {3, 4, 5} := (mem_filter.1 hNK).2
    rcases hclass M hMS with rfl | rfl | ⟨t1, z1, rfl⟩
    · exact hMt.1 rfl
    · exact hMt.2 rfl
    rcases hclass N hNS with rfl | rfl | ⟨t2, z2, rfl⟩
    · exact hNt.1 rfl
    · exact hNt.2 rfl
    have hdisj : Disjoint (eK t1 z1) (eK t2 z2) :=
      hanc_disj _ hMS _ hNS hMN a (mem_filter.1 hMcl).2 (mem_filter.1 hNcl).2
    have ht12 : t1 ≠ t2 := fun h => disjoint_left.1 hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hz12 : z1 ≠ z2 := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hget : ∀ sgn, a ∈ bad sgn → col3 sgn t1 z1 = col3 sgn t2 z2 := by
      intro sgn ha
      obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha
      rw [hcl] at hA hB
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · rw [hA, mem_singleton.1 hB] at hEq; simpa [hcolK_eK] using hEq
      · rw [mem_singleton.1 hA, hB] at hEq; simpa [hcolK_eK] using hEq.symm
      · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
    exact hcol3_excl t1 z1 t2 z2 ht12 hz12 ⟨hget true ht, hget false hf⟩
  have hsum_bad : (bad true).card + (bad false).card ≤ 4 := by
    rw [← card_union_of_disjoint hbad_disj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hPle4
  have hex_sgn : ∃ sgn : Bool, (bad sgn).card ≤ 2 := by
    by_cases h : (bad true).card ≤ 2
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨sgn, hbad_le2⟩ := hex_sgn
  -- Bouw de ≤ 2 lijnen om naar kleur 3 te verplaatsen (C₆-duivenhokprincipe bij 2 conflicten!):
  have hex_shift : ∃ R : Finset (Finset (Fin 6)),
      R ⊆ K33 ∧
      (∀ M ∈ R, ∀ N ∈ R, M ≠ N → Disjoint M N ∧ ∀ a, ¬ (anc M = some a ∧ anc N = some a)) ∧
      (∀ a ∈ bad sgn, ∃ M ∈ cls a, M ∈ R) := by
    by_cases h0 : (bad sgn).card = 0
    · refine ⟨∅, empty_subset _, by simp, fun a ha => ?_⟩
      rw [card_eq_zero.1 h0] at ha; exact absurd ha (notMem_empty _)
    by_cases h1 : (bad sgn).card = 1
    · obtain ⟨a1, ha1eq⟩ := card_eq_one.1 h1
      have ha1 : a1 ∈ bad sgn := ha1eq ▸ mem_singleton_self a1
      obtain ⟨M1, N1, _, hcl1⟩ := card_eq_two.1 (mem_filter.1 (mem_filter.1 ha1).1).2
      have hM1cl : M1 ∈ cls a1 := hcl1 ▸ mem_insert_self _ _
      refine ⟨{M1}, singleton_subset_iff.2 (mem_filter.1 hM1cl).1, ?_, ?_⟩
      · intro M hM N hN hne
        exact absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne
      · intro a ha; rw [ha1eq, mem_singleton] at ha; subst ha
        exact ⟨M1, hM1cl, mem_singleton_self _⟩
    · have h2 : (bad sgn).card = 2 := by omega
      obtain ⟨a1, a2, ha12, hbeq⟩ := card_eq_two.1 h2
      have ha1 : a1 ∈ bad sgn := hbeq ▸ mem_insert_self _ _
      have ha2 : a2 ∈ bad sgn := hbeq ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨M1, N1, hMN1, hcl1⟩ := card_eq_two.1 (mem_filter.1 (mem_filter.1 ha1).1).2
      obtain ⟨M2, N2, hMN2, hcl2⟩ := card_eq_two.1 (mem_filter.1 (mem_filter.1 ha2).1).2
      have hM1cl : M1 ∈ cls a1 := hcl1 ▸ mem_insert_self _ _
      have hN1cl : N1 ∈ cls a1 := hcl1 ▸ mem_insert_of_mem (mem_singleton_self _)
      have hM2cl : M2 ∈ cls a2 := hcl2 ▸ mem_insert_self _ _
      have hN2cl : N2 ∈ cls a2 := hcl2 ▸ mem_insert_of_mem (mem_singleton_self _)
      have getTZ : ∀ M ∈ K33, ∃ t z : Fin 3, M = eK t z := by
        intro M hM; obtain ⟨hMS, hMT, hMZ⟩ := mem_filter.1 hM
        rcases hclass M hMS with rfl | rfl | h
        · exact absurd rfl hMT
        · exact absurd rfl hMZ
        · exact h
      obtain ⟨t1, z1, rfl⟩ := getTZ M1 (mem_filter.1 hM1cl).1
      obtain ⟨t1', z1', rfl⟩ := getTZ N1 (mem_filter.1 hN1cl).1
      obtain ⟨t2, z2, rfl⟩ := getTZ M2 (mem_filter.1 hM2cl).1
      obtain ⟨t2', z2', rfl⟩ := getTZ N2 (mem_filter.1 hN2cl).1
      have hd1 := hanc_disj _ (mem_filter.1 (mem_filter.1 hM1cl).1).1
        _ (mem_filter.1 (mem_filter.1 hN1cl).1).1 hMN1 a1 (mem_filter.1 hM1cl).2 (mem_filter.1 hN1cl).2
      have hd2 := hanc_disj _ (mem_filter.1 (mem_filter.1 hM2cl).1).1
        _ (mem_filter.1 (mem_filter.1 hN2cl).1).1 hMN2 a2 (mem_filter.1 hM2cl).2 (mem_filter.1 hN2cl).2
      have ht1 : t1 ≠ t1' := fun h => disjoint_left.1 hd1 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      have hz1 : z1 ≠ z1' := fun h => disjoint_left.1 hd1 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have ht2 : t2 ≠ t2' := fun h => disjoint_left.1 hd2 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      have hz2 : z2 ≠ z2' := fun h => disjoint_left.1 hd2 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hcol1 : col3 sgn t1 z1 = col3 sgn t1' z1' := by
        obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha1
        rw [hcl1] at hA hB
        rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
        · exact absurd (hA.trans hB.symm) hne
        · rw [hA, mem_singleton.1 hB] at hEq; simpa [hcolK_eK] using hEq
        · rw [mem_singleton.1 hA, hB] at hEq; simpa [hcolK_eK] using hEq.symm
        · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
      have hcol2 : col3 sgn t2 z2 = col3 sgn t2' z2' := by
        obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha2
        rw [hcl2] at hA hB
        rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
        · exact absurd (hA.trans hB.symm) hne
        · rw [hA, mem_singleton.1 hB] at hEq; simpa [hcolK_eK] using hEq
        · rw [mem_singleton.1 hA, hB] at hEq; simpa [hcolK_eK] using hEq.symm
        · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
      have hne_col : col3 sgn t1 z1 ≠ col3 sgn t2 z2 := by
        intro heq
        -- 4 verschillende lijnen met dezelfde kleur in een 3-kleuring van K_{3,3} onmogelijk!
        have hM1M2 : eK t1 z1 ≠ eK t2 z2 := fun h => ha12 (Option.some.inj
          ((mem_filter.1 hM1cl).2.symm.trans (h ▸ (mem_filter.1 hM2cl).2)))
        have hM1N2 : eK t1 z1 ≠ eK t2' z2' := fun h => ha12 (Option.some.inj
          ((mem_filter.1 hM1cl).2.symm.trans (h ▸ (mem_filter.1 hN2cl).2)))
        have hN1M2 : eK t1' z1' ≠ eK t2 z2 := fun h => ha12 (Option.some.inj
          ((mem_filter.1 hN1cl).2.symm.trans (h ▸ (mem_filter.1 hM2cl).2)))
        have hN1N2 : eK t1' z1' ≠ eK t2' z2' := fun h => ha12 (Option.some.inj
          ((mem_filter.1 hN1cl).2.symm.trans (h ▸ (mem_filter.1 hN2cl).2)))
        have h4t : ∀ a b : Fin 3 × Fin 3, eK a.1 a.2 ≠ eK b.1 b.2 →
            col3 sgn a.1 a.2 = col3 sgn b.1 b.2 → a.1 ≠ b.1 := by
          intro a b hne' hce hteq
          have hzne : a.2 ≠ b.2 := fun hz => hne' (by rw [hteq, hz])
          exact hcol3_prop sgn a.1 a.2 b.1 b.2 (fun _ => hzne) (fun hz => absurd hz hzne) (Or.inl hteq) hce
        have h12 : t1 ≠ t2 := h4t (t1, z1) (t2, z2) hM1M2 heq
        have h12' : t1 ≠ t2' := h4t (t1, z1) (t2', z2') hM1N2 (heq.trans hcol2)
        have h1'2 : t1' ≠ t2 := h4t (t1', z1') (t2, z2) hN1M2 (hcol1.symm.trans heq)
        have h1'2' : t1' ≠ t2' := h4t (t1', z1') (t2', z2') hN1N2 (hcol1.symm.trans (heq.trans hcol2))
        have hcard4 : ({t1, t1', t2, t2'} : Finset (Fin 3)).card = 4 := by
          rw [card_insert_of_notMem (by simp [ht1, h12, h12']),
            card_insert_of_notMem (by simp [h1'2, h1'2']), card_pair ht2]
        have hle3 : ({t1, t1', t2, t2'} : Finset (Fin 3)).card ≤ 3 := (card_le_univ _).trans (by simp)
        omega
      have hdisj_eK : ∀ a b c d : Fin 3, a ≠ c → b ≠ d → Disjoint (eK a b) (eK c d) := by decide
      have hexp : ∃ E1 ∈ cls a1, ∃ E2 ∈ cls a2, Disjoint E1 E2 := by
        rcases k33_c6_disj sgn t1 z1 t1' z1' t2 z2 t2' z2' ht1 hz1 ht2 hz2 hcol1 hcol2 hne_col with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨eK t1 z1, hM1cl, eK t2 z2, hM2cl, hdisj_eK _ _ _ _ h1 h2⟩
        · exact ⟨eK t1 z1, hM1cl, eK t2' z2', hN2cl, hdisj_eK _ _ _ _ h1 h2⟩
        · exact ⟨eK t1' z1', hN1cl, eK t2 z2, hM2cl, hdisj_eK _ _ _ _ h1 h2⟩
        · exact ⟨eK t1' z1', hN1cl, eK t2' z2', hN2cl, hdisj_eK _ _ _ _ h1 h2⟩
      obtain ⟨E1, hE1cl, E2, hE2cl, hEdisj⟩ := hexp
      refine ⟨{E1, E2}, ?_, ?_, ?_⟩
      · intro M hM; rcases mem_insert.1 hM with rfl | hM
        · exact (mem_filter.1 hE1cl).1
        · rw [mem_singleton.1 hM]; exact (mem_filter.1 hE2cl).1
      · intro M hM N hN hne
        rcases mem_insert.1 hM with hM | hM <;> rcases mem_insert.1 hN with hN | hN
        · exact absurd (hM.trans hN.symm) hne
        · rw [hM, mem_singleton.1 hN]
          exact ⟨hEdisj, fun a ⟨ha1', ha2'⟩ => ha12 (Option.some.inj
            ((mem_filter.1 hE1cl).2.symm.trans (ha1'.trans (ha2'.symm.trans (mem_filter.1 hE2cl).2))))⟩
        · rw [mem_singleton.1 hM, hN]
          exact ⟨hEdisj.symm, fun a ⟨ha2', ha1'⟩ => ha12 (Option.some.inj
            ((mem_filter.1 hE1cl).2.symm.trans (ha1'.trans (ha2'.symm.trans (mem_filter.1 hE2cl).2))))⟩
        · exact absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne
      · intro a ha; rw [hbeq] at ha
        rcases mem_insert.1 ha with rfl | ha
        · exact ⟨E1, hE1cl, mem_insert_self _ _⟩
        · rw [mem_singleton.1 ha]; exact ⟨E2, hE2cl, mem_insert_of_mem (mem_singleton_self _)⟩
  obtain ⟨R, hRK, hRprop, hRhit⟩ := hex_shift
  -- Finale 6-kleuring: T → 4, Z → 5, M ∈ R → 3, anders colK sgn M ∈ {0, 1, 2}!
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if M = {0, 1, 2} then 4
    else if M = {3, 4, 5} then 5
    else if M ∈ R then 3
    else Fin.castLE (by omega) (colK sgn M)
  refine ⟨col, ?_⟩
  intro M hM N hN hne hconf hEq
  by_cases hMT : M = {0, 1, 2} <;> by_cases hNT : N = {0, 1, 2}
  · exact hne (hMT.trans hNT.symm)
  · have hMc : col M = 4 := by simp [col, hMT]
    have hNc : col N ≠ 4 := by
      simp only [col, ite_eq_right hNT]
      split_ifs
      · decide
      · decide
      · have := (colK sgn N).isLt; simp [Fin.ext_iff]; omega
    exact hNc (hEq.symm.trans hMc)
  · have hNc : col N = 4 := by simp [col, hNT]
    have hMc : col M ≠ 4 := by
      simp only [col, ite_eq_right hMT]
      split_ifs
      · decide
      · decide
      · have := (colK sgn M).isLt; simp [Fin.ext_iff]; omega
    exact hMc (hEq.trans hNc)
  · by_cases hMZ : M = {3, 4, 5} <;> by_cases hNZ : N = {3, 4, 5}
    · exact hne (hMZ.trans hNZ.symm)
    · have hMc : col M = 5 := by simp only [col, ite_eq_right hMT, ite_eq_left hMZ]
      have hNc : col N ≠ 5 := by
        simp only [col, ite_eq_right hNT, ite_eq_right hNZ]
        split_ifs
        · decide
        · have := (colK sgn N).isLt; simp [Fin.ext_iff]; omega
      exact hNc (hEq.symm.trans hMc)
    · have hNc : col N = 5 := by simp only [col, ite_eq_right hNT, ite_eq_left hNZ]
      have hMc : col M ≠ 5 := by
        simp only [col, ite_eq_right hMT, ite_eq_right hMZ]
        split_ifs
        · decide
        · have := (colK sgn M).isLt; simp [Fin.ext_iff]; omega
      exact hMc (hEq.trans hNc)
    · by_cases hMR : M ∈ R <;> by_cases hNR : N ∈ R
      · obtain ⟨hd, ha⟩ := hRprop M hMR N hNR hne
        rcases hconf with hnd | ⟨a, ha1, ha2⟩
        · exact hnd hd
        · exact ha a ⟨ha1, ha2⟩
      · have hMc : col M = 3 := by simp only [col, ite_eq_right hMT, ite_eq_right hMZ, ite_eq_left hMR]
        have hNc : col N ≠ 3 := by
          simp only [col, ite_eq_right hNT, ite_eq_right hNZ, ite_eq_right hNR]
          have := (colK sgn N).isLt; simp [Fin.ext_iff]; omega
        exact hNc (hEq.symm.trans hMc)
      · have hNc : col N = 3 := by simp only [col, ite_eq_right hNT, ite_eq_right hNZ, ite_eq_left hNR]
        have hMc : col M ≠ 3 := by
          simp only [col, ite_eq_right hMT, ite_eq_right hMZ, ite_eq_right hMR]
          have := (colK sgn M).isLt; simp [Fin.ext_iff]; omega
        exact hMc (hEq.trans hNc)
      · simp only [col, ite_eq_right hMT, ite_eq_right hMZ, ite_eq_right hMR,
          ite_eq_right hNT, ite_eq_right hNZ, ite_eq_right hNR] at hEq
        have h3Eq : colK sgn M = colK sgn N := Fin.castLE_injective _ hEq
        rcases hclass M hM with rfl | rfl | ⟨t1, z1, rfl⟩
        · exact hMT rfl
        · exact hMZ rfl
        rcases hclass N hN with rfl | rfl | ⟨t2, z2, rfl⟩
        · exact hNT rfl
        · exact hNZ rfl
        rw [hcolK_eK, hcolK_eK] at h3Eq
        rcases hconf with hnd | ⟨a, ha1, ha2⟩
        · have hne_tz : t1 ≠ t2 ∨ z1 ≠ z2 := by
            by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
          have hhit_tz : t1 = t2 ∨ z1 = z2 := by
            obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
            rcases mem_insert.1 hx1 with rfl | hx1
            · rcases mem_insert.1 hx2 with h1 | h1
              · left; exact Fin.castLE_injective _ h1
              · rw [mem_singleton] at h1; exfalso
                have := Fin.ext_iff.1 h1; dsimp [toT, toZ] at this; omega
            · rw [mem_singleton.1 hx1] at hx2
              rcases mem_insert.1 hx2 with h1 | h1
              · exfalso; have := Fin.ext_iff.1 h1; dsimp [toT, toZ] at this; omega
              · right; rw [mem_singleton] at h1; apply Fin.ext; simp [toZ, Fin.ext_iff] at h1; omega
          exact hcol3_prop sgn t1 z1 t2 z2
            (fun ht => hne_tz.resolve_left (not_not.2 ht))
            (fun hz => hne_tz.resolve_right (not_not.2 hz)) hhit_tz h3Eq
        · have hMcl : eK t1 z1 ∈ cls a := mem_filter.2 ⟨mem_filter.2 ⟨hM, hMT, hMZ⟩, ha1⟩
          have hNcl : eK t2 z2 ∈ cls a := mem_filter.2 ⟨mem_filter.2 ⟨hN, hNT, hNZ⟩, ha2⟩
          have hge2 : 2 ≤ (cls a).card := by
            rw [← card_pair hne]; apply card_le_card
            intro x hx; rcases mem_insert.1 hx with rfl | hx
            · exact hMcl
            · rw [mem_singleton.1 hx]; exact hNcl
          have hle2 : (cls a).card ≤ 2 :=
            (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hanc_card a)
          have haP : a ∈ P := mem_filter.2 ⟨mem_univ _, le_antisymm hle2 hge2⟩
          have habad : a ∈ bad sgn :=
            mem_filter.2 ⟨haP, eK t1 z1, hMcl, eK t2 z2, hNcl, hne, by simpa [hcolK_eK] using h3Eq⟩
          obtain ⟨E, hEcl, hER⟩ := hRhit a habad
          have hclEq : cls a = {eK t1 z1, eK t2 z2} :=
            eq_of_subset_of_card_le (fun x hx => by
              by_contra hx2
              have h3 : 3 ≤ (cls a).card := by
                have hsub : ({x, eK t1 z1, eK t2 z2} : Finset (Finset (Fin 6))) ⊆ cls a := by
                  intro y hy; rcases mem_insert.1 hy with rfl | hy
                  · exact hx
                  · rcases mem_insert.1 hy with rfl | hy
                    · exact hMcl
                    · rw [mem_singleton.1 hy]; exact hNcl
                have hc3 : ({x, eK t1 z1, eK t2 z2} : Finset (Finset (Fin 6))).card = 3 := by
                  rw [card_insert_of_notMem hx2, card_pair hne]
                exact hc3 ▸ card_le_card hsub
              omega) (by rw [card_pair hne]; exact hge2)
          rw [hclEq] at hEcl
          rcases mem_insert.1 hEcl with rfl | hEcl
          · exact hMR hER
          · rw [mem_singleton.1 hEcl] at hER; exact hNR hER

/-- Geval 4B (`sp6[6]`): unieke 3-lijn `T = {0,1,2}`, overige 12 lijnen zijn de 3 paren van
`Z = {3,4,5}` en de 9 paren van `K_{3,3}`. Bewijs via Even/Odd + verschuiving op de `Z`-driehoek! -/
theorem sp6_unique_triple_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (huniq : ∀ M ∈ S, M ≠ {0, 1, 2} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  let toT (t : Fin 3) : Fin 6 := Fin.castLE (by omega) t
  let toZ (z : Fin 3) : Fin 6 := ⟨z.val + 3, by omega⟩
  let eK (t z : Fin 3) : Finset (Fin 6) := {toT t, toZ z}
  let eZ (w : Fin 3) : Finset (Fin 6) :=
    match w with | 0 => {4, 5} | 1 => {3, 5} | 2 => {3, 4}
  have heZ_disj : ∀ t w : Fin 3, Disjoint (eK t w) (eZ w) := by decide
  have heZ_T_disj : ∀ w : Fin 3, Disjoint ({0, 1, 2} : Finset (Fin 6)) (eZ w) := by decide
  have heK_inj : ∀ t1 z1 t2 z2 : Fin 3, eK t1 z1 = eK t2 z2 → t1 = t2 ∧ z1 = z2 := by decide
  have heZ_inj : ∀ w1 w2 : Fin 3, eZ w1 = eZ w2 → w1 = w2 := by decide
  have heK_ne_eZ : ∀ t z w : Fin 3, eK t z ≠ eZ w := by decide
  have hlt3_mem : ∀ x : Fin 6, x.val < 3 → x ∈ ({0, 1, 2} : Finset (Fin 6)) := by decide
  have hge3_or : ∀ x : Fin 6, ¬ x.val < 3 → x = 3 ∨ x = 4 ∨ x = 5 := by decide
  have hclass : ∀ M ∈ S, M = {0, 1, 2} ∨ (∃ w : Fin 3, M = eZ w) ∨ (∃ t z : Fin 3, M = eK t z) := by
    intro M hM
    by_cases hMT : M = {0, 1, 2}; · exact Or.inl hMT
    right
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (huniq M hM hMT)
    have hnotbothT : ¬ (u.val < 3 ∧ v.val < 3) := fun ⟨hu, hv⟩ =>
      hMT (ls6_eq hS hM hT huv (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (hlt3_mem u hu) (hlt3_mem v hv))
    by_cases hu : u.val < 3
    · right
      have hv : ¬ v.val < 3 := fun h => hnotbothT ⟨hu, h⟩
      refine ⟨⟨u.val, hu⟩, ⟨v.val - 3, by omega⟩, ?_⟩
      have h1 : toT ⟨u.val, hu⟩ = u := by apply Fin.ext; rfl
      have h2 : toZ ⟨v.val - 3, by omega⟩ = v := by apply Fin.ext; dsimp [toZ]; omega
      simp only [eK, h1, h2]
    · by_cases hv : v.val < 3
      · right
        refine ⟨⟨v.val, hv⟩, ⟨u.val - 3, by omega⟩, ?_⟩
        have h1 : toT ⟨v.val, hv⟩ = v := by apply Fin.ext; rfl
        have h2 : toZ ⟨u.val - 3, by omega⟩ = u := by apply Fin.ext; dsimp [toZ]; omega
        simp only [eK, h1, h2, pair_comm]
      · left
        rcases hge3_or u hu with rfl | rfl | rfl <;> rcases hge3_or v hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, by simp [eZ, pair_comm]⟩
        · exact absurd rfl huv
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [eZ, pair_comm]⟩
        · exact ⟨0, by simp [eZ, pair_comm]⟩
        · exact absurd rfl huv
  let col3 (sgn : Bool) (t z : Fin 3) : Fin 3 := if sgn then t + z else z - t
  have hcol3_prop : ∀ sgn t1 z1 t2 z2, (t1 = t2 → z1 ≠ z2) → (z1 = z2 → t1 ≠ t2) →
      (t1 = t2 ∨ z1 = z2) → col3 sgn t1 z1 ≠ col3 sgn t2 z2 := by decide
  have hcol3_excl : ∀ t1 z1 t2 z2 : Fin 3, t1 ≠ t2 → z1 ≠ z2 →
      ¬ (col3 true t1 z1 = col3 true t2 z2 ∧ col3 false t1 z1 = col3 false t2 z2) := by decide
  let K33 : Finset (Finset (Fin 6)) := S.filter (fun M => ∃ t z : Fin 3, M = eK t z)
  have hK33_card : K33.card ≤ 9 := by
    have hsub : K33 ⊆ ((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3))).image (fun p => eK p.1 p.2) := by
      intro M hM; obtain ⟨t, z, rfl⟩ := (mem_filter.1 hM).2
      exact mem_image.2 ⟨(t, z), mem_product.2 ⟨mem_univ _, mem_univ _⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  let cls (a : Fin 6) : Finset (Finset (Fin 6)) := K33.filter (fun M => anc M = some a)
  let P : Finset (Fin 6) := univ.filter (fun a => (cls a).card = 2)
  have hPle4 : P.card ≤ 4 := by
    have hdisj_cls : (P : Set (Fin 6)).PairwiseDisjoint cls := by
      intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro M hMa hMb
      exact hab (Option.some.inj ((mem_filter.1 hMa).2.symm.trans (mem_filter.1 hMb).2))
    have hbi : P.biUnion cls ⊆ K33 := fun M hM => by
      obtain ⟨a, _, hMa⟩ := mem_biUnion.1 hM; exact (mem_filter.1 hMa).1
    have hsum : (P.biUnion cls).card = 2 * P.card := by
      rw [card_biUnion hdisj_cls, sum_congr rfl (fun a ha => (mem_filter.1 ha).2), sum_const]
      change P.card * 2 = 2 * P.card; omega
    have := (card_le_card hbi).trans hK33_card; omega
  let colK (sgn : Bool) (M : Finset (Fin 6)) : Fin 3 :=
    if h : ∃ p : Fin 3 × Fin 3, M = eK p.1 p.2 then col3 sgn (Classical.choose h).1 (Classical.choose h).2 else 0
  have hcolK_eK : ∀ sgn t z, colK sgn (eK t z) = col3 sgn t z := by
    intro sgn t z
    have hex : ∃ p : Fin 3 × Fin 3, eK t z = eK p.1 p.2 := ⟨(t, z), rfl⟩
    obtain ⟨h1, h2⟩ := heK_inj t z (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex)
    simp only [colK, dite_eq_left hex, ← h1, ← h2]
  let bad (sgn : Bool) : Finset (Fin 6) :=
    P.filter (fun a => ∃ M ∈ cls a, ∃ N ∈ cls a, M ≠ N ∧ colK sgn M = colK sgn N)
  have hbad_disj : Disjoint (bad true) (bad false) := by
    rw [disjoint_left]; intro a ht hf
    obtain ⟨M, N, hMN, hcl⟩ := card_eq_two.1 (mem_filter.1 (mem_filter.1 ht).1).2
    have hMcl : M ∈ cls a := hcl ▸ mem_insert_self _ _
    have hNcl : N ∈ cls a := hcl ▸ mem_insert_of_mem (mem_singleton_self _)
    have hMK : M ∈ K33 := (mem_filter.1 hMcl).1
    have hNK : N ∈ K33 := (mem_filter.1 hNcl).1
    obtain ⟨t1, z1, rfl⟩ := (mem_filter.1 hMK).2
    obtain ⟨t2, z2, rfl⟩ := (mem_filter.1 hNK).2
    have hdisj := hanc_disj _ (mem_filter.1 hMK).1 _ (mem_filter.1 hNK).1 hMN a
      (mem_filter.1 hMcl).2 (mem_filter.1 hNcl).2
    have ht12 : t1 ≠ t2 := fun h => disjoint_left.1 hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hz12 : z1 ≠ z2 := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hget : ∀ sgn, a ∈ bad sgn → col3 sgn t1 z1 = col3 sgn t2 z2 := by
      intro sgn ha; obtain ⟨_, A, hA, B, hB, hne, hEq⟩ := mem_filter.1 ha
      rw [hcl] at hA hB
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · rw [hA, mem_singleton.1 hB] at hEq; simpa [hcolK_eK] using hEq
      · rw [mem_singleton.1 hA, hB] at hEq; simpa [hcolK_eK] using hEq.symm
      · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
    exact hcol3_excl t1 z1 t2 z2 ht12 hz12 ⟨hget true ht, hget false hf⟩
  -- T heeft hoogstens één ankerpartner onder {eZ 0, eZ 1, eZ 2}!
  have hT_bad_uniq : ∀ w1 w2 : Fin 3,
      (∃ k, anc {0, 1, 2} = some k ∧ anc (eZ w1) = some k) →
      (∃ k, anc {0, 1, 2} = some k ∧ anc (eZ w2) = some k) →
      eZ w1 ∈ S → eZ w2 ∈ S → w1 = w2 := by
    intro w1 w2 ⟨k1, h1a, h1b⟩ ⟨k2, h2a, h2b⟩ hS1 hS2
    have hk : k1 = k2 := Option.some.inj (h1a.symm.trans h2a); subst hk
    by_contra hne
    have hneE : eZ w1 ≠ eZ w2 := fun h => hne (heZ_inj w1 w2 h)
    have hneT1 : ({0, 1, 2} : Finset (Fin 6)) ≠ eZ w1 := by fin_cases w1 <;> decide
    have hneT2 : ({0, 1, 2} : Finset (Fin 6)) ≠ eZ w2 := by fin_cases w2 <;> decide
    have h3 : 3 ≤ (S.filter (fun M => anc M = some k1)).card := by
      have hsub : ({({0, 1, 2} : Finset (Fin 6)), eZ w1, eZ w2} : Finset (Finset (Fin 6))) ⊆
          S.filter (fun M => anc M = some k1) := by
        intro M hM; rcases mem_insert.1 hM with rfl | hM
        · exact mem_filter.2 ⟨hT, h1a⟩
        · rcases mem_insert.1 hM with rfl | hM
          · exact mem_filter.2 ⟨hS1, h1b⟩
          · rw [mem_singleton.1 hM]; exact mem_filter.2 ⟨hS2, h2b⟩
      have hc3 : ({({0, 1, 2} : Finset (Fin 6)), eZ w1, eZ w2} : Finset (Finset (Fin 6))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hneT1, hneT2]), card_pair hneE]
      exact hc3 ▸ card_le_card hsub
    have := hanc_card k1; omega
  -- Kernclaim: er bestaat (sgn, wT, R) zó dat:
  --  (1) T niet ankerverbonden is met eZ wT,
  --  (2) R ⊆ K33 heeft voor elke a ∈ bad sgn één lijn M ∈ cls a ∩ R met Z-eindpunt ≠ wT,
  --  (3) alle lijnen van R hebben paarsgewijs verschillende Z-eindpunten (en dus ook verschillende
  --      kleuren 3 + w, want |R| ≤ 2 en elke lijn van R heeft zijn anker al vol in K33!).
  have hsum_bad : (bad true).card + (bad false).card ≤ 4 := by
    rw [← card_union_of_disjoint hbad_disj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hPle4
  -- Voor elke a ∈ bad sgn bevat cls a twee lijnen met twee verschillende Z-eindpunten!
  have hcls_two_z : ∀ sgn, ∀ a ∈ bad sgn,
      ∃ t1 z1 t2 z2 : Fin 3, z1 ≠ z2 ∧ eK t1 z1 ∈ cls a ∧ eK t2 z2 ∈ cls a ∧
        cls a = {eK t1 z1, eK t2 z2} := by
    intro sgn a ha
    obtain ⟨M, N, hMN, hcl⟩ := card_eq_two.1 (mem_filter.1 (mem_filter.1 ha).1).2
    have hMcl : M ∈ cls a := hcl ▸ mem_insert_self _ _
    have hNcl : N ∈ cls a := hcl ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨t1, z1, rfl⟩ := (mem_filter.1 (mem_filter.1 hMcl).1).2
    obtain ⟨t2, z2, rfl⟩ := (mem_filter.1 (mem_filter.1 hNcl).1).2
    have hd := hanc_disj _ (mem_filter.1 (mem_filter.1 hMcl).1).1
      _ (mem_filter.1 (mem_filter.1 hNcl).1).1 hMN a (mem_filter.1 hMcl).2 (mem_filter.1 hNcl).2
    have hz12 : z1 ≠ z2 := fun h => disjoint_left.1 hd (mem_insert_of_mem (mem_singleton_self _))
      (h ▸ mem_insert_of_mem (mem_singleton_self _))
    exact ⟨t1, z1, t2, z2, hz12, hMcl, hNcl, hcl⟩
  -- Hulplemma: kies sgn, wT en verschoven lijnen!
  -- Als een sgn hoogstens 1 conflict heeft, klaar! Als beide sgn precies 2 conflicten hebben,
  -- kunnen niet alle 4 paren in K_{3,3} hetzelfde punt w* ∈ Fin 3 mijden (6 randen < 8 randen)!
  let goodChoice (sgn : Bool) (wT : Fin 3) (R : Finset (Finset (Fin 6))) : Prop :=
    (eZ wT ∈ S → ∀ k, ¬ (anc {0, 1, 2} = some k ∧ anc (eZ wT) = some k)) ∧
    R ⊆ K33 ∧
    (∀ M ∈ R, ∃ a ∈ bad sgn, M ∈ cls a) ∧
    (∀ a ∈ bad sgn, ∃ M ∈ cls a, M ∈ R) ∧
    (∀ M ∈ R, ∃ t z : Fin 3, M = eK t z ∧ z ≠ wT) ∧
    (∀ M ∈ R, ∀ N ∈ R, M ≠ N → ∀ t1 z1 t2 z2 : Fin 3, M = eK t1 z1 → N = eK t2 z2 → z1 ≠ z2)
  have hex_good : ∃ sgn wT R, goodChoice sgn wT R := by
    -- Eerst: voor elke sgn met (bad sgn).card ≤ 1 is het triviaal!
    have hle1 : ∀ sgn, (bad sgn).card ≤ 1 → ∃ wT R, goodChoice sgn wT R := by
      intro sgn h1
      by_cases h0 : (bad sgn).card = 0
      · -- Kies wT ≠ enige slechte w van T:
        have hexw : ∃ w : Fin 3, eZ w ∈ S → ∀ k, ¬ (anc {0, 1, 2} = some k ∧ anc (eZ w) = some k) := by
          by_contra hno; push Not at hno
          obtain ⟨h0S, k0, hk0⟩ := hno 0
          obtain ⟨h1S, k1, hk1⟩ := hno 1
          exact absurd (hT_bad_uniq 0 1 ⟨k0, hk0⟩ ⟨k1, hk1⟩ h0S h1S) (by decide)
        obtain ⟨wT, hwT⟩ := hexw
        refine ⟨wT, ∅, hwT, empty_subset _, by simp, fun a ha => ?_, by simp, by simp⟩
        rw [card_eq_zero.1 h0] at ha; exact absurd ha (notMem_empty _)
      · have hc1 : (bad sgn).card = 1 := by omega
        obtain ⟨a1, ha1eq⟩ := card_eq_one.1 hc1
        have ha1b : a1 ∈ bad sgn := ha1eq ▸ mem_singleton_self a1
        obtain ⟨t1, z1, t2, z2, hz12, h1cl, h2cl, _⟩ := hcls_two_z sgn a1 ha1b
        -- Van de 3 waarden voor wT is hoogstens 1 verboden door T, dus minstens één van
        -- (z1, wT≠z1) of (z2, wT≠z2) werkt!
        have hexw : ∃ M ∈ ({eK t1 z1, eK t2 z2} : Finset (Finset (Fin 6))),
            ∃ z : Fin 3, (M = eK t1 z1 ∧ z = z1 ∨ M = eK t2 z2 ∧ z = z2) ∧
            ∃ wT : Fin 3, wT ≠ z ∧ (eZ wT ∈ S → ∀ k, ¬ (anc {0, 1, 2} = some k ∧ anc (eZ wT) = some k)) := by
          by_cases hb : eZ z1 ∈ S ∧ ∃ k, anc {0, 1, 2} = some k ∧ anc (eZ z1) = some k
          · -- z1 is de unieke slechte w van T; zet R = {eK t1 z1} en wT = z2!
            refine ⟨eK t1 z1, mem_insert_self _ _, z1, Or.inl ⟨rfl, rfl⟩, z2, hz12.symm, ?_⟩
            intro hS2 k hk2
            exact hz12 (hT_bad_uniq z1 z2 hb.2 ⟨k, hk2⟩ hb.1 hS2)
          · -- z1 is goed voor T! Zet R = {eK t2 z2} en wT = z1!
            refine ⟨eK t2 z2, mem_insert_of_mem (mem_singleton_self _), z2, Or.inr ⟨rfl, rfl⟩, z1, hz12, ?_⟩
            intro hS1 k hk1; exact hb ⟨hS1, k, hk1⟩
        obtain ⟨M, _, z, hMz, wT, hwTz, hwT⟩ := hexw
        have hMcl : M ∈ cls a1 := by
          rcases hMz with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h1cl
          · exact h2cl
        refine ⟨wT, {M}, hwT, singleton_subset_iff.2 (mem_filter.1 hMcl).1,
          fun N hN => ⟨a1, ha1b, mem_singleton.1 hN ▸ hMcl⟩, ?_, ?_, ?_⟩
        · intro a ha; rw [ha1eq, mem_singleton] at ha; subst ha
          exact ⟨M, hMcl, mem_singleton_self _⟩
        · intro N hN; rw [mem_singleton.1 hN]
          rcases hMz with ⟨hM, hz⟩ | ⟨hM, hz⟩
          · rw [hM]; exact ⟨t1, z1, rfl, hz ▸ hwTz.symm⟩
          · rw [hM]; exact ⟨t2, z2, rfl, hz ▸ hwTz.symm⟩
        · intro A hA B hB hne; exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
    by_cases htl1 : (bad true).card ≤ 1
    · obtain ⟨wT, R, hg⟩ := hle1 true htl1; exact ⟨true, wT, R, hg⟩
    by_cases hfl1 : (bad false).card ≤ 1
    · obtain ⟨wT, R, hg⟩ := hle1 false hfl1; exact ⟨false, wT, R, hg⟩
    -- Beide sgn hebben precies 2 conflicten (samen 4 = alle paren in P!):
    have ht2 : (bad true).card = 2 := by omega
    have hf2 : (bad false).card = 2 := by omega
    -- Hulplemma voor 2 conflicten bij een gegeven sgn: lukt tenzij er een slechte w* van T is
    -- én beide paren van bad sgn precies w* mijden!
    have htry2 : ∀ sgn, (bad sgn).card = 2 →
        (∃ wT R, goodChoice sgn wT R) ∨
        (∃ wStar : Fin 3, eZ wStar ∈ S ∧ (∃ k, anc {0, 1, 2} = some k ∧ anc (eZ wStar) = some k) ∧
          ∀ a ∈ bad sgn, ∀ M ∈ cls a, ∀ t z : Fin 3, M = eK t z → z ≠ wStar) := by
      intro sgn hc2
      obtain ⟨a1, a2, ha12, hbeq⟩ := card_eq_two.1 hc2
      have ha1b : a1 ∈ bad sgn := hbeq ▸ mem_insert_self _ _
      have ha2b : a2 ∈ bad sgn := hbeq ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨t1, z1, t1', z1', hz1, h1a, h1b, hcl1⟩ := hcls_two_z sgn a1 ha1b
      obtain ⟨t2, z2, t2', z2', hz2, h2a, h2b, hcl2⟩ := hcls_two_z sgn a2 ha2b
      -- Helper om direct (wT, {M1, M2}) te bouwen bij zA ≠ zB en wT goed:
      have mk2 : ∀ M1 M2, M1 ∈ cls a1 → M2 ∈ cls a2 →
          ∀ tA zA tB zB wT : Fin 3, M1 = eK tA zA → M2 = eK tB zB →
          zA ≠ zB → wT ≠ zA → wT ≠ zB →
          (eZ wT ∈ S → ∀ k, ¬ (anc {0, 1, 2} = some k ∧ anc (eZ wT) = some k)) →
          goodChoice sgn wT {M1, M2} := by
        intro M1 M2 hM1 hM2 tA zA tB zB wT rfl rfl hAB hwA hwB hwT
        refine ⟨hwT, ?_, ?_, ?_, ?_, ?_⟩
        · intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact (mem_filter.1 hM1).1
          · rw [mem_singleton.1 hM]; exact (mem_filter.1 hM2).1
        · intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact ⟨a1, ha1b, hM1⟩
          · rw [mem_singleton.1 hM]; exact ⟨a2, ha2b, hM2⟩
        · intro a ha; rw [hbeq] at ha; rcases mem_insert.1 ha with rfl | ha
          · exact ⟨eK tA zA, hM1, mem_insert_self _ _⟩
          · rw [mem_singleton.1 ha]; exact ⟨eK tB zB, hM2, mem_insert_of_mem (mem_singleton_self _)⟩
        · intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact ⟨tA, zA, rfl, hwA.symm⟩
          · rw [mem_singleton.1 hM]; exact ⟨tB, zB, rfl, hwB.symm⟩
        · intro A hA B hB hne tX zX tY zY hAX hBY
          rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
          · exact absurd (hA.trans hB.symm) hne
          · rw [hA] at hAX; rw [mem_singleton.1 hB] at hBY
            rw [← (heK_inj _ _ _ _ hAX).2, ← (heK_inj _ _ _ _ hBY).2]; exact hAB
          · rw [mem_singleton.1 hA] at hAX; rw [hB] at hBY
            rw [← (heK_inj _ _ _ _ hAX).2, ← (heK_inj _ _ _ _ hBY).2]; exact hAB.symm
          · exact absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne
      -- Test of T überhaupt een slechte w* heeft:
      by_cases hexStar : ∃ wStar : Fin 3, eZ wStar ∈ S ∧ ∃ k, anc {0, 1, 2} = some k ∧ anc (eZ wStar) = some k
      · obtain ⟨wStar, hSw, hkStar⟩ := hexStar
        have hgood_other : ∀ w : Fin 3, w ≠ wStar →
            (eZ w ∈ S → ∀ k, ¬ (anc {0, 1, 2} = some k ∧ anc (eZ w) = some k)) := by
          intro w hne hSw' k hk'
          exact hne (hT_bad_uniq w wStar ⟨k, hk'⟩ hkStar hSw' hSw)
        -- Als een van z1, z1', z2, z2' gelijk is aan wStar, zet die in R zodat wT ≠ wStar!
        by_cases h11 : z1 = wStar
        · -- Kies M1 = eK t1 z1 (met z1 = wStar), kies M2 ∈ {eK t2 z2, eK t2' z2'} met z ≠ wStar:
          by_cases h21 : z2 = wStar
          · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z2' := by
              fin_cases wStar <;> fin_cases z2' <;> decide
            obtain ⟨wT, hw1, hw2⟩ := hwT_ex
            exact Or.inl ⟨wT, {eK t1 z1, eK t2' z2'},
              mk2 _ _ h1a h2b t1 z1 t2' z2' wT rfl rfl (by omega) (by omega) hw2 (hgood_other wT hw1)⟩
          · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z2 := by
              fin_cases wStar <;> fin_cases z2 <;> decide
            obtain ⟨wT, hw1, hw2⟩ := hwT_ex
            exact Or.inl ⟨wT, {eK t1 z1, eK t2 z2},
              mk2 _ _ h1a h2a t1 z1 t2 z2 wT rfl rfl (by omega) (by omega) hw2 (hgood_other wT hw1)⟩
        by_cases h12 : z1' = wStar
        · by_cases h21 : z2 = wStar
          · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z2' := by
              fin_cases wStar <;> fin_cases z2' <;> decide
            obtain ⟨wT, hw1, hw2⟩ := hwT_ex
            exact Or.inl ⟨wT, {eK t1' z1', eK t2' z2'},
              mk2 _ _ h1b h2b t1' z1' t2' z2' wT rfl rfl (by omega) (by omega) hw2 (hgood_other wT hw1)⟩
          · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z2 := by
              fin_cases wStar <;> fin_cases z2 <;> decide
            obtain ⟨wT, hw1, hw2⟩ := hwT_ex
            exact Or.inl ⟨wT, {eK t1' z1', eK t2 z2},
              mk2 _ _ h1b h2a t1' z1' t2 z2 wT rfl rfl (by omega) (by omega) hw2 (hgood_other wT hw1)⟩
        by_cases h21 : z2 = wStar
        · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z1 := by
            fin_cases wStar <;> fin_cases z1 <;> decide
          obtain ⟨wT, hw1, hw2⟩ := hwT_ex
          exact Or.inl ⟨wT, {eK t1 z1, eK t2 z2},
            mk2 _ _ h1a h2a t1 z1 t2 z2 wT rfl rfl (by omega) hw2 (by omega) (hgood_other wT hw1)⟩
        by_cases h22 : z2' = wStar
        · have hwT_ex : ∃ wT : Fin 3, wT ≠ wStar ∧ wT ≠ z1 := by
            fin_cases wStar <;> fin_cases z1 <;> decide
          obtain ⟨wT, hw1, hw2⟩ := hwT_ex
          exact Or.inl ⟨wT, {eK t1 z1, eK t2' z2'},
            mk2 _ _ h1a h2b t1 z1 t2' z2' wT rfl rfl (by omega) hw2 (by omega) (hgood_other wT hw1)⟩
        -- Alle 4 zijn ongelijk aan wStar!
        right; refine ⟨wStar, hSw, hkStar, ?_⟩
        intro a ha M hMcl t z rfl
        rw [hbeq] at ha
        rcases mem_insert.1 ha with rfl | ha
        · rw [hcl1] at hMcl
          rcases mem_insert.1 hMcl with h | h
          · rw [(heK_inj _ _ _ _ h).2]; exact h11
          · rw [(heK_inj _ _ _ _ (mem_singleton.1 h)).2]; exact h12
        · rw [mem_singleton.1 ha] at hMcl; rw [hcl2] at hMcl
          rcases mem_insert.1 hMcl with h | h
          · rw [(heK_inj _ _ _ _ h).2]; exact h21
          · rw [(heK_inj _ _ _ _ (mem_singleton.1 h)).2]; exact h22
      · -- Geen enkele w is slecht voor T! Kies gewoon z1 en een van {z2, z2'} ongelijk aan z1!
        push Not at hexStar
        by_cases h12 : z1 = z2
        · have hwT_ex : ∃ wT : Fin 3, wT ≠ z1 ∧ wT ≠ z2' := by
            fin_cases z1 <;> fin_cases z2' <;> decide
          obtain ⟨wT, hw1, hw2⟩ := hwT_ex
          exact Or.inl ⟨wT, {eK t1 z1, eK t2' z2'},
            mk2 _ _ h1a h2b t1 z1 t2' z2' wT rfl rfl (by omega) hw1 hw2
              (fun hSw k ⟨h1, h2⟩ => hexStar wT hSw k h1 h2)⟩
        · have hwT_ex : ∃ wT : Fin 3, wT ≠ z1 ∧ wT ≠ z2 := by
            fin_cases z1 <;> fin_cases z2 <;> decide
          obtain ⟨wT, hw1, hw2⟩ := hwT_ex
          exact Or.inl ⟨wT, {eK t1 z1, eK t2 z2},
            mk2 _ _ h1a h2a t1 z1 t2 z2 wT rfl rfl h12 hw1 hw2
              (fun hSw k ⟨h1, h2⟩ => hexStar wT hSw k h1 h2)⟩
    rcases htry2 true ht2 with ⟨wT, R, hg⟩ | ⟨w1, hSw1, hk1, hmiss1⟩
    · exact ⟨true, wT, R, hg⟩
    rcases htry2 false hf2 with ⟨wT, R, hg⟩ | ⟨w2, hSw2, hk2, hmiss2⟩
    · exact ⟨false, wT, R, hg⟩
    -- Tegenspraak: w1 = w2, en alle 4 paren in bad true ∪ bad false (8 verschillende randen!)
    -- mijden w1, terwijl K_{3,3} zonder w1 slechts 3 × 2 = 6 randen heeft!
    exfalso
    have hw12 : w1 = w2 := hT_bad_uniq w1 w2 hk1 hk2 hSw1 hSw2
    subst hw12
    let U := bad true ∪ bad false
    have hUcard : U.card = 4 := by rw [card_union_of_disjoint hbad_disj, ht2, hf2]
    have hdisj_U : (U : Set (Fin 6)).PairwiseDisjoint cls := by
      intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro M hMa hMb
      exact hab (Option.some.inj ((mem_filter.1 hMa).2.symm.trans (mem_filter.1 hMb).2))
    have hbi_card : (U.biUnion cls).card = 8 := by
      rw [card_biUnion hdisj_U, sum_congr rfl (fun a ha => by
        rcases mem_union.1 ha with h | h
        · exact (mem_filter.1 (mem_filter.1 h).1).2
        · exact (mem_filter.1 (mem_filter.1 h).1).2), sum_const, hUcard]; simp
    have hbi_sub : U.biUnion cls ⊆
        ((univ : Finset (Fin 3)) ×ˢ ((univ : Finset (Fin 3)).erase w1)).image (fun p => eK p.1 p.2) := by
      intro M hM
      obtain ⟨a, haU, hMa⟩ := mem_biUnion.1 hM
      obtain ⟨t, z, rfl⟩ := (mem_filter.1 (mem_filter.1 hMa).1).2
      have hne : z ≠ w1 := by
        rcases mem_union.1 haU with ht | hf
        · exact hmiss1 a ht _ hMa t z rfl
        · exact hmiss2 a hf _ hMa t z rfl
      exact mem_image.2 ⟨(t, z), mem_product.2 ⟨mem_univ _, mem_erase.2 ⟨hne, mem_univ _⟩⟩, rfl⟩
    have hle6 : (U.biUnion cls).card ≤ 6 := by
      calc (U.biUnion cls).card
          ≤ (((univ : Finset (Fin 3)) ×ˢ ((univ : Finset (Fin 3)).erase w1)).image (fun p => eK p.1 p.2)).card :=
            card_le_card hbi_sub
        _ ≤ ((univ : Finset (Fin 3)) ×ˢ ((univ : Finset (Fin 3)).erase w1)).card := card_image_le
        _ = 6 := by rw [card_product, card_erase_of_mem (mem_univ w1)]; simp
    omega
  obtain ⟨sgn, wT, R, hwT_anc, hRK, hRcls, hRhit, hRne, hRdisjZ⟩ := hex_good
  -- Bouw nu de 6-kleuring!
  --   T → 3 + wT
  --   eZ w → 3 + w
  --   eK t z ∈ R → 3 + z
  --   eK t z ∉ R → col3 sgn t z (in {0, 1, 2})
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if M = {0, 1, 2} then ⟨wT.val + 3, by omega⟩
    else if hZ : ∃ w : Fin 3, M = eZ w then ⟨(Classical.choose hZ).val + 3, by omega⟩
    else if hR : M ∈ R then
      if hK : ∃ p : Fin 3 × Fin 3, M = eK p.1 p.2 then ⟨(Classical.choose hK).2.val + 3, by omega⟩
      else 0
    else Fin.castLE (by omega) (colK sgn M)
  have hcol_T : col {0, 1, 2} = ⟨wT.val + 3, by omega⟩ := by simp [col]
  have hcol_eZ : ∀ w : Fin 3, col (eZ w) = ⟨w.val + 3, by omega⟩ := by
    intro w
    have hneT : eZ w ≠ {0, 1, 2} := by fin_cases w <;> decide
    have hex : ∃ w' : Fin 3, eZ w = eZ w' := ⟨w, rfl⟩
    have hc : Classical.choose hex = w := (heZ_inj w _ (Classical.choose_spec hex)).symm
    simp only [col, ite_eq_right hneT, dite_eq_left hex, hc]
  have hcol_eK_R : ∀ t z : Fin 3, eK t z ∈ R → col (eK t z) = ⟨z.val + 3, by omega⟩ := by
    intro t z hR
    have hneT : eK t z ≠ {0, 1, 2} := by fin_cases t <;> fin_cases z <;> decide
    have hneZ : ¬ ∃ w : Fin 3, eK t z = eZ w := fun ⟨w, h⟩ => heK_ne_eZ t z w h
    have hex : ∃ p : Fin 3 × Fin 3, eK t z = eK p.1 p.2 := ⟨(t, z), rfl⟩
    have hc := (heK_inj t z (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex)).2
    simp only [col, ite_eq_right hneT, dite_eq_right hneZ, dite_eq_left hR, dite_eq_left hex, ← hc]
  have hcol_eK_nR : ∀ t z : Fin 3, eK t z ∉ R → col (eK t z) = Fin.castLE (by omega) (col3 sgn t z) := by
    intro t z hnR
    have hneT : eK t z ≠ {0, 1, 2} := by fin_cases t <;> fin_cases z <;> decide
    have hneZ : ¬ ∃ w : Fin 3, eK t z = eZ w := fun ⟨w, h⟩ => heK_ne_eZ t z w h
    simp only [col, ite_eq_right hneT, dite_eq_right hneZ, dite_eq_right hnR, hcolK_eK]
  -- Elke lijn M ∈ R heeft zijn anker al vol (2 lijnen) binnen K33, dus kan geen anker delen buiten K33!
  have hR_anc_K33 : ∀ M ∈ R, ∀ N ∈ S, N ∉ K33 → ∀ k, ¬ (anc M = some k ∧ anc N = some k) := by
    intro M hMR N hNS hNK k ⟨h1, h2⟩
    obtain ⟨a, ha_bad, hMcl⟩ := hRcls M hMR
    have hka : k = a := Option.some.inj (h1.symm.trans (mem_filter.1 hMcl).2)
    subst hka
    have hcard2 : (cls k).card = 2 := (mem_filter.1 (mem_filter.1 ha_bad).1).2
    have hnot : N ∉ cls k := fun h => hNK (mem_filter.1 h).1
    have h3 : 3 ≤ (S.filter (fun X => anc X = some k)).card := by
      have hsub : insert N (cls k) ⊆ S.filter (fun X => anc X = some k) := by
        intro X hX; rcases mem_insert.1 hX with rfl | hX
        · exact mem_filter.2 ⟨hNS, h2⟩
        · exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hX).1).1, (mem_filter.1 hX).2⟩
      have hc : (insert N (cls k)).card = 3 := by rw [card_insert_of_notMem hnot, hcard2]
      exact hc ▸ card_le_card hsub
    have := hanc_card k; omega
  have hZ_not_K33 : ∀ w : Fin 3, eZ w ∉ K33 := by
    intro w h; obtain ⟨t, z, heq⟩ := (mem_filter.1 h).2
    exact heK_ne_eZ t z w heq.symm
  refine ⟨col, ?_⟩
  intro M hM N hN hne hconf hEq
  rcases hclass M hM with rfl | ⟨w1, rfl⟩ | ⟨t1, z1, rfl⟩ <;>
    rcases hclass N hN with rfl | ⟨w2, rfl⟩ | ⟨t2, z2, rfl⟩
  · exact hne rfl
  · rw [hcol_T, hcol_eZ] at hEq
    have hw : wT = w2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
    subst hw
    rcases hconf with hnd | ⟨k, hk1, hk2⟩
    · exact hnd (heZ_T_disj wT)
    · exact hwT_anc hN k ⟨hk1, hk2⟩
  · by_cases hR2 : eK t2 z2 ∈ R
    · rw [hcol_T, hcol_eK_R _ _ hR2] at hEq
      have hw : wT = z2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
      obtain ⟨t', z', heq', hne'⟩ := hRne _ hR2
      rw [(heK_inj _ _ _ _ heq').2] at hw; exact hne' hw.symm
    · rw [hcol_T, hcol_eK_nR _ _ hR2] at hEq
      have := (col3 sgn t2 z2).isLt; simp [Fin.ext_iff] at hEq; omega
  · rw [hcol_eZ, hcol_T] at hEq
    have hw : w1 = wT := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
    subst hw
    rcases hconf with hnd | ⟨k, hk1, hk2⟩
    · exact hnd (heZ_T_disj w1).symm
    · exact hwT_anc hM k ⟨hk2, hk1⟩
  · rw [hcol_eZ, hcol_eZ] at hEq
    have hw : w1 = w2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
    exact hne (by rw [hw])
  · by_cases hR2 : eK t2 z2 ∈ R
    · rw [hcol_eZ, hcol_eK_R _ _ hR2] at hEq
      have hw : w1 = z2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
      subst hw
      rcases hconf with hnd | ⟨k, hk1, hk2⟩
      · exact hnd (heZ_disj t2 w1).symm
      · exact hR_anc_K33 _ hR2 _ hM (hZ_not_K33 w1) k ⟨hk2, hk1⟩
    · rw [hcol_eZ, hcol_eK_nR _ _ hR2] at hEq
      have := (col3 sgn t2 z2).isLt; simp [Fin.ext_iff] at hEq; omega
  · by_cases hR1 : eK t1 z1 ∈ R
    · rw [hcol_eK_R _ _ hR1, hcol_T] at hEq
      have hw : z1 = wT := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
      obtain ⟨t', z', heq', hne'⟩ := hRne _ hR1
      rw [(heK_inj _ _ _ _ heq').2] at hw; exact hne' hw
    · rw [hcol_eK_nR _ _ hR1, hcol_T] at hEq
      have := (col3 sgn t1 z1).isLt; simp [Fin.ext_iff] at hEq; omega
  · by_cases hR1 : eK t1 z1 ∈ R
    · rw [hcol_eK_R _ _ hR1, hcol_eZ] at hEq
      have hw : z1 = w2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
      subst hw
      rcases hconf with hnd | ⟨k, hk1, hk2⟩
      · exact hnd (heZ_disj t1 z1)
      · exact hR_anc_K33 _ hR1 _ hN (hZ_not_K33 z1) k ⟨hk1, hk2⟩
    · rw [hcol_eK_nR _ _ hR1, hcol_eZ] at hEq
      have := (col3 sgn t1 z1).isLt; simp [Fin.ext_iff] at hEq; omega
  · by_cases hR1 : eK t1 z1 ∈ R <;> by_cases hR2 : eK t2 z2 ∈ R
    · rw [hcol_eK_R _ _ hR1, hcol_eK_R _ _ hR2] at hEq
      have hz : z1 = z2 := by apply Fin.ext; simp [Fin.ext_iff] at hEq; omega
      exact hRdisjZ _ hR1 _ hR2 hne t1 z1 t2 z2 rfl rfl hz
    · rw [hcol_eK_R _ _ hR1, hcol_eK_nR _ _ hR2] at hEq
      have := (col3 sgn t2 z2).isLt; simp [Fin.ext_iff] at hEq; omega
    · rw [hcol_eK_nR _ _ hR1, hcol_eK_R _ _ hR2] at hEq
      have := (col3 sgn t1 z1).isLt; simp [Fin.ext_iff] at hEq; omega
    · rw [hcol_eK_nR _ _ hR1, hcol_eK_nR _ _ hR2] at hEq
      have h3Eq : col3 sgn t1 z1 = col3 sgn t2 z2 := Fin.castLE_injective _ hEq
      rcases hconf with hnd | ⟨a, ha1, ha2⟩
      · have hne_tz : t1 ≠ t2 ∨ z1 ≠ z2 := by
          by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
        have hhit_tz : t1 = t2 ∨ z1 = z2 := by
          obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
          rcases mem_insert.1 hx1 with rfl | hx1
          · rcases mem_insert.1 hx2 with h1 | h1
            · left; exact Fin.castLE_injective _ h1
            · rw [mem_singleton] at h1; exfalso
              have := Fin.ext_iff.1 h1; dsimp [toT, toZ] at this; omega
          · rw [mem_singleton.1 hx1] at hx2
            rcases mem_insert.1 hx2 with h1 | h1
            · exfalso; have := Fin.ext_iff.1 h1; dsimp [toT, toZ] at this; omega
            · right; rw [mem_singleton] at h1; apply Fin.ext; simp [toZ, Fin.ext_iff] at h1; omega
        exact hcol3_prop sgn t1 z1 t2 z2
          (fun ht => hne_tz.resolve_left (not_not.2 ht))
          (fun hz => hne_tz.resolve_right (not_not.2 hz)) hhit_tz h3Eq
      · have hMcl : eK t1 z1 ∈ cls a := mem_filter.2 ⟨mem_filter.2 ⟨hM, t1, z1, rfl⟩, ha1⟩
        have hNcl : eK t2 z2 ∈ cls a := mem_filter.2 ⟨mem_filter.2 ⟨hN, t2, z2, rfl⟩, ha2⟩
        have hge2 : 2 ≤ (cls a).card := by
          rw [← card_pair hne]; apply card_le_card
          intro x hx; rcases mem_insert.1 hx with rfl | hx
          · exact hMcl
          · rw [mem_singleton.1 hx]; exact hNcl
        have hle2 : (cls a).card ≤ 2 :=
          (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hanc_card a)
        have haP : a ∈ P := mem_filter.2 ⟨mem_univ _, le_antisymm hle2 hge2⟩
        have habad : a ∈ bad sgn :=
          mem_filter.2 ⟨haP, eK t1 z1, hMcl, eK t2 z2, hNcl, hne, by simpa [hcolK_eK] using h3Eq⟩
        obtain ⟨E, hEcl, hER⟩ := hRhit a habad
        have hclEq : cls a = {eK t1 z1, eK t2 z2} :=
          eq_of_subset_of_card_le (fun x hx => by
            by_contra hx2
            have h3 : 3 ≤ (cls a).card := by
              have hsub : ({x, eK t1 z1, eK t2 z2} : Finset (Finset (Fin 6))) ⊆ cls a := by
                intro y hy; rcases mem_insert.1 hy with rfl | hy
                · exact hx
                · rcases mem_insert.1 hy with rfl | hy
                  · exact hMcl
                  · rw [mem_singleton.1 hy]; exact hNcl
              have hc3 : ({x, eK t1 z1, eK t2 z2} : Finset (Finset (Fin 6))).card = 3 := by
                rw [card_insert_of_notMem hx2, card_pair hne]
              exact hc3 ▸ card_le_card hsub
            omega) (by rw [card_pair hne]; exact hge2)
        rw [hclEq] at hEcl
        rcases mem_insert.1 hEcl with rfl | hEcl
        · exact hR1 hER
        · rw [mem_singleton.1 hEcl] at hER; exact hR2 hER

end EFL13Rank6
