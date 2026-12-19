module
public import EFL13.SkPhases
@[expose] public section

/-! Lemma A* (Claude, `claude-skeletdekking/RESULTAAT.md`): remove the pair lines in certificate
order, then all triples, then the skeleton. With condition (C2*) on the triangles of the residual
graph this works for every number of triples. -/
namespace EFLSK
open Finset EFLF3

/-- The triangle bound `Σ_p (k(p) + ⌊(d_R(p) + zc)/2⌋ - 1) ≤ 12`, written without subtraction. -/
def Cert.TriOK (c : Cert) (zc : ℕ) (a b d : Fin 13) : Prop :=
  c.k a + (c.deg a + zc) / 2 + (c.k b + (c.deg b + zc) / 2) + (c.k d + (c.deg d + zc) / 2) ≤ 15

instance (c : Cert) (zc : ℕ) (a b d : Fin 13) : Decidable (c.TriOK zc a b d) := by
  unfold Cert.TriOK; infer_instance

/-- Lemma A*: the certificate condition, at most thirteen skeleton lines, and (C2*) for every
triangle of the residual graph. -/
def Cert.StarCheck (c : Cert) : Prop :=
  c.Check ∧ c.lines.card ≤ 13 ∧
    ∀ a b d : Fin 13, c.resid a b → c.resid a d → c.resid b d → c.TriOK 0 a b d

instance (c : Cert) : Decidable c.StarCheck := by
  unfold Cert.StarCheck Cert.TriOK; infer_instance

/-- Removal rank of Lemma A*: pair lines by position, then triples, then the skeleton. -/
def Cert.rankS (c : Cert) (L : Finset (Fin 13)) : ℕ :=
  if 4 ≤ L.card then c.order.length + 2 else c.rank L

theorem rank_le_succ (c : Cert) (L : Finset (Fin 13)) : c.rank L ≤ c.order.length + 1 := by
  by_cases h : 3 ≤ L.card
  · rw [rank_big c h]
  · have := rank_small c (show L.card < 3 by omega)
    omega

/-- Lemma A*, degenerate form: no bound on the number of triples. -/
theorem star_certificate_degenerate (c : Cert) (hc : c.StarCheck) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines) : Degenerate 12 Q := by
  obtain ⟨chk, k13, tri⟩ := hc
  apply degenerate_of_rank c.rankS
  intro L hl
  by_cases big : 4 ≤ L.card
  · have lk : L ∈ c.lines := hK ▸ mem_filter.mpr ⟨hl, big⟩
    have sub : Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ c.rankS L ≤ c.rankS M) ⊆ c.lines.erase L := by
      intro M hm
      obtain ⟨mq, ne, _, r⟩ := mem_filter.mp hm
      simp only [Cert.rankS, big, ite_true] at r
      have : 4 ≤ M.card := by
        by_contra h
        simp only [h, ite_false] at r
        have := rank_le_succ c M
        omega
      exact mem_erase.mpr ⟨ne, hK ▸ mem_filter.mpr ⟨mq, this⟩⟩
    have := card_le_card sub
    have := card_erase_of_mem lk
    omega
  have rL : c.rankS L = c.rank L := by simp [Cert.rankS, big]
  by_cases three : L.card = 3
  · apply triple_phase linear hK size hl three ∅
    · intro p _ N nq prN _ two
      rw [rL, rank_big c (by omega)] at prN
      have : ¬4 ≤ N.card := by omega
      simp only [Cert.rankS, this, ite_false] at prN
      have := rank_small c (show N.card < 3 by omega)
      omega
    · intro a b d hM ab ad bd
      have m := fun u v (hu : u ∈ ({a, b, d} : Finset (Fin 13))) (hv : v ∈ ({a, b, d} : Finset (Fin 13)))
        (ne : u ≠ v) => resid_of_mem linear hK hl (by omega) (hM ▸ hu) (hM ▸ hv) ne
      have := tri a b d (m a b (by simp) (by simp) ab) (m a d (by simp) (by simp) ad)
        (m b d (by simp) (by simp) bd)
      simpa [Cert.TriOK] using this
  · have two : L.card = 2 := by have := size L hl; omega
    obtain ⟨x, u, ne, rfl⟩ := card_eq_two.mp two
    have ap := resid_of_mem linear hK hl (by rw [two]; omega) (mem_insert_self x {u})
      (mem_insert_of_mem (mem_singleton_self u)) ne
    apply pair_phase linear hK size c.rankS ne hl (chk x u ap)
    intro M _ r
    rw [rL] at r
    by_cases mb : 4 ≤ M.card
    · rw [rank_big c (L := M) (by omega)]
      have := rank_small c (show ({x, u} : Finset (Fin 13)).card < 3 by omega)
      omega
    · simpa [Cert.rankS, mb] using r

/-- Lemma A*: thirteen colours for every number of triples. -/
theorem star_certificate_sound (c : Cert) (hc : c.StarCheck) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M :=
  subtype_colour (colour_of_degenerate (star_certificate_degenerate c hc Q size linear hK))

/-- Degeneracy for every family with skeleton `L` carries over to every family whose skeleton
is mapped onto `L` by a permutation of the points. -/
theorem degenerate_of_skeleton_image (L : Fam)
    (H : ∀ Q' : Fam, (∀ M ∈ Q', 2 ≤ M.card) → (∀ M ∈ Q', ∀ N ∈ Q', M ≠ N → (M ∩ N).card ≤ 1) →
      Q'.filter (fun M => 4 ≤ M.card) = L → Degenerate 12 Q')
    (Q : Fam) (size : ∀ M ∈ Q, 2 ≤ M.card) (linear : ∀ M ∈ Q, ∀ N ∈ Q, M ≠ N → (M ∩ N).card ≤ 1)
    (e : Fin 13 ≃ Fin 13) (he : (Q.filter (fun M => 4 ≤ M.card)).image (·.image e) = L) : Degenerate 12 Q := by
  have card (M : Finset (Fin 13)) : (M.image e).card = M.card := card_image_of_injective _ e.injective
  apply degenerate_transport e
  apply H
  · intro L' hl'
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hl'
    rw [card]
    exact size M hm
  · intro L' hl' M' hm' ne
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hm'
    rw [← image_inter _ _ e.injective, card]
    exact linear L hl M hm (fun eq => ne (congrArg _ eq))
  · rw [filter_card_image e Q (fun n => 4 ≤ n), he]

/-- Lemma A* along a point permutation. -/
theorem star_transport (c : Cert) (hc : c.StarCheck) (Q : Fam) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (e : Fin 13 ≃ Fin 13)
    (he : (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines) : Degenerate 12 Q :=
  degenerate_of_skeleton_image c.lines (fun Q' s l h => star_certificate_degenerate c hc Q' s l h)
    Q size linear e he

end EFLSK

#check @EFLSK.star_certificate_sound
#check @EFLSK.star_certificate_degenerate
