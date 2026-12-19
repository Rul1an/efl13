module
public import EFL13.SkLemmaA
@[expose] public section

/-! Phase bounds shared by Lemma A* and Lemma A′: pair lines removed in certificate order under
any rank that agrees with it, and triples removed after all pair lines without the bundle point. -/
namespace EFLSK
open Finset EFLF3

/-- Number of residual neighbours of `p`. -/
def Cert.deg (c : Cert) (p : Fin 13) : ℕ := (univ.filter (fun u => c.resid p u)).card

section Family
variable {c : Cert} {Q : Fam}
  (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
  (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines)
include linear hK

/-- A pair line removed by any rank `r` that keeps every line of at least the certificate rank
later meets at most 12 lines still present. -/
theorem pair_phase (size : ∀ L ∈ Q, 2 ≤ L.card) (r : Finset (Fin 13) → ℕ) {x u : Fin 13} (ne : x ≠ u)
    (hl : {x, u} ∈ Q) (hb : c.beta x u + c.beta u x ≤ 14)
    (mono : ∀ M ∈ Q, r {x, u} ≤ r M → c.rank {x, u} ≤ c.rank M) :
    (Q.filter (fun M => M ≠ {x, u} ∧ ({x, u} ∩ M).Nonempty ∧ r {x, u} ≤ r M)).card ≤ 12 := by
  have flip : ({u, x} : Finset (Fin 13)) = {x, u} := pair_comm u x
  have sx := star_bound linear hK size ne hl
  have su := star_bound linear hK size ne.symm (flip ▸ hl)
  rw [flip] at su
  have sub : Q.filter (fun M => M ≠ {x, u} ∧ ({x, u} ∩ M).Nonempty ∧ r {x, u} ≤ r M) ⊆
      Q.filter (fun M => M ≠ {x, u} ∧ x ∈ M ∧ c.rank {x, u} ≤ c.rank M) ∪
      Q.filter (fun M => M ≠ {x, u} ∧ u ∈ M ∧ c.rank {x, u} ≤ c.rank M) := by
    intro M hm
    obtain ⟨mq, mne, ⟨v, hv⟩, rr⟩ := mem_filter.mp hm
    obtain ⟨vl, vm⟩ := mem_inter.mp hv
    have r' := mono M mq rr
    rcases mem_insert.mp vl with rfl | vu
    · exact mem_union_left _ (mem_filter.mpr ⟨mq, mne, vm, r'⟩)
    · rw [mem_singleton.mp vu] at vm
      exact mem_union_right _ (mem_filter.mpr ⟨mq, mne, vm, r'⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Lines through `p` other than the triple `M` that are still present: at most `k(p)` long
lines, and short lines whose other points are residual neighbours of `p`, each pair among them
having its second point in `Z`. -/
theorem triple_point (size : ∀ L ∈ Q, 2 ≤ L.card) {M : Finset (Fin 13)} (hm : M ∈ Q)
    (c3 : M.card = 3) {p : Fin 13} (hp : p ∈ M) (Z : Finset (Fin 13)) (pr : Finset (Fin 13) → Prop)
    [DecidablePred pr] (hpr : ∀ N ∈ Q, pr N → p ∈ N → N.card = 2 → ∀ w ∈ N.erase p, w ∈ Z) :
    (Q.filter (fun N => N ≠ M ∧ p ∈ N ∧ pr N)).card + 1 ≤ c.k p + (c.deg p + Z.card) / 2 := by
  set S := Q.filter (fun N => N ≠ M ∧ p ∈ N ∧ pr N)
  set T := S.filter (fun N => ¬4 ≤ N.card)
  have split : (S.filter (fun N => 4 ≤ N.card)).card + T.card = S.card := card_filter_add_card_filter_not _
  have longB : (S.filter (fun N => 4 ≤ N.card)).card ≤ c.k p := by
    refine le_trans (card_le_card ?_) (k_spec c p)
    intro N hn
    obtain ⟨hs, big⟩ := mem_filter.mp hn
    obtain ⟨nq, _, pn, _⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hK ▸ mem_filter.mpr ⟨nq, big⟩, pn⟩
  have mT : M ∉ T := fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 rfl
  set Np := univ.filter (fun u => c.resid p u)
  have facts : ∀ N ∈ insert M T, N ∈ Q ∧ p ∈ N ∧ N.card ≤ 3 := by
    intro N hn
    rcases mem_insert.mp hn with rfl | hn
    · exact ⟨hm, hp, by omega⟩
    · obtain ⟨hs, small⟩ := mem_filter.mp hn
      obtain ⟨nq, _, pn, _⟩ := mem_filter.mp hs
      exact ⟨nq, pn, by omega⟩
  have inNp : ∀ N ∈ insert M T, N.erase p ⊆ Np := fun N hn v hv => mem_filter.mpr ⟨mem_univ _,
    resid_of_mem linear hK (facts N hn).1 (facts N hn).2.2 (facts N hn).2.1 (mem_of_mem_erase hv)
      (ne_of_mem_erase hv).symm⟩
  have each : ∀ N ∈ insert M T, 2 ≤ ((N.erase p) ∩ Np).card + ((N.erase p) ∩ Z).card := by
    intro N hn
    obtain ⟨nq, pn, small⟩ := facts N hn
    rw [inter_eq_left.mpr (inNp N hn), card_erase_of_mem pn]
    by_cases two : N.card = 2
    · have prN : pr N := by
        rcases mem_insert.mp hn with rfl | hn
        · omega
        · exact (mem_filter.mp (mem_filter.mp hn).1).2.2.2
      obtain ⟨w, hw⟩ := card_eq_one.mp (show (N.erase p).card = 1 by rw [card_erase_of_mem pn, two])
      have wm : w ∈ N.erase p := hw ▸ mem_singleton_self w
      have := card_pos.mpr ⟨w, mem_inter.mpr ⟨wm, hpr N nq prN pn two w wm⟩⟩
      omega
    · have := size N nq
      omega
  have disj : ∀ N ∈ insert M T, ∀ N' ∈ insert M T, N ≠ N' → Disjoint (N.erase p) (N'.erase p) := by
    intro N hn N' hn' ne
    refine disjoint_left.mpr (fun v hv hv' => ?_)
    have two := two_le_inter (ne_of_mem_erase hv).symm (facts N hn).2.1 (mem_of_mem_erase hv)
      (facts N' hn').2.1 (mem_of_mem_erase hv')
    have := linear N (facts N hn).1 N' (facts N' hn').1 ne
    omega
  have d1 := pieces (insert M T) (fun N => (N.erase p) ∩ Np) Np (fun _ _ => inter_subset_right)
    (fun N hn N' hn' ne => (disj N hn N' hn' ne).mono inter_subset_left inter_subset_left)
  have d2 := pieces (insert M T) (fun N => (N.erase p) ∩ Z) Z (fun _ _ => inter_subset_right)
    (fun N hn N' hn' ne => (disj N hn N' hn' ne).mono inter_subset_left inter_subset_left)
  have s := sum_le_sum each
  rw [sum_add_distrib] at s
  have two : (∑ _N ∈ insert M T, 2) = 2 * (insert M T).card := by simp [mul_comm]
  rw [two, card_insert_of_notMem mT] at s
  have hdeg : c.deg p = Np.card := rfl
  rw [hdeg]
  omega

/-- A triple whose three points satisfy `triple_point` meets at most 12 lines still present. -/
theorem triple_phase (size : ∀ L ∈ Q, 2 ≤ L.card) {M : Finset (Fin 13)} (hm : M ∈ Q) (c3 : M.card = 3)
    (Z : Finset (Fin 13)) (pr : Finset (Fin 13) → Prop) [DecidablePred pr]
    (hpr : ∀ p ∈ M, ∀ N ∈ Q, pr N → p ∈ N → N.card = 2 → ∀ w ∈ N.erase p, w ∈ Z)
    (hsum : ∀ a b d : Fin 13, M = {a, b, d} → a ≠ b → a ≠ d → b ≠ d →
      c.k a + (c.deg a + Z.card) / 2 + (c.k b + (c.deg b + Z.card) / 2) +
        (c.k d + (c.deg d + Z.card) / 2) ≤ 15) :
    (Q.filter (fun N => N ≠ M ∧ (M ∩ N).Nonempty ∧ pr N)).card ≤ 12 := by
  obtain ⟨a, b, d, ab, ad, bd, hM⟩ := card_eq_three.mp c3
  have pt := fun p hp => triple_point linear hK size hm c3 hp Z pr (hpr p hp)
  have ha := pt a (by simp [hM])
  have hb := pt b (by simp [hM])
  have hd := pt d (by simp [hM])
  have sub : Q.filter (fun N => N ≠ M ∧ (M ∩ N).Nonempty ∧ pr N) ⊆
      Q.filter (fun N => N ≠ M ∧ a ∈ N ∧ pr N) ∪ Q.filter (fun N => N ≠ M ∧ b ∈ N ∧ pr N) ∪
      Q.filter (fun N => N ≠ M ∧ d ∈ N ∧ pr N) := by
    intro N hn
    obtain ⟨nq, ne, ⟨v, hv⟩, prN⟩ := mem_filter.mp hn
    obtain ⟨vm, vn⟩ := mem_inter.mp hv
    rw [hM] at vm
    simp only [mem_insert, mem_singleton] at vm
    rcases vm with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨nq, ne, vn, prN⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨nq, ne, vn, prN⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨nq, ne, vn, prN⟩)
  have := card_le_card sub
  have := card_union_le (Q.filter (fun N => N ≠ M ∧ a ∈ N ∧ pr N) ∪
    Q.filter (fun N => N ≠ M ∧ b ∈ N ∧ pr N)) (Q.filter (fun N => N ≠ M ∧ d ∈ N ∧ pr N))
  have := card_union_le (Q.filter (fun N => N ≠ M ∧ a ∈ N ∧ pr N))
    (Q.filter (fun N => N ≠ M ∧ b ∈ N ∧ pr N))
  have := hsum a b d hM ab ad bd
  omega

end Family

end EFLSK

