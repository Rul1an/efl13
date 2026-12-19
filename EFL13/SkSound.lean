module
public import EFL13.SkCert
@[expose] public section

/-! Soundness of the skeleton certificate (Lemma A): remove the pair lines in certificate
order, then all lines with at least three points. -/
namespace EFLSK
open Finset EFLF3

theorem mem_maskSet {m : ℕ} {x : Fin 13} : x ∈ maskSet m ↔ m.testBit x.val = true := by
  simp [maskSet]

theorem mem_lines {c : Cert} {L : Finset (Fin 13)} : L ∈ c.lines ↔ ∃ m ∈ c.skel, maskSet m = L := by
  simp [Cert.lines]

theorem joined_spec {c : Cert} {a b : Fin 13} (h : c.joined a b = true) :
    ∃ L ∈ c.lines, a ∈ L ∧ b ∈ L := by
  obtain ⟨m, hm, hab⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hab
  exact ⟨maskSet m, mem_lines.mpr ⟨m, hm, rfl⟩, mem_maskSet.mpr hab.1, mem_maskSet.mpr hab.2⟩

theorem resid_comm {c : Cert} {a b : Fin 13} (h : c.resid a b) : c.resid b a := by
  refine ⟨h.1.symm, ?_⟩
  have e : c.joined b a = c.joined a b := by
    unfold Cert.joined
    congr 1
    funext m
    exact Bool.and_comm _ _
  rw [e]
  exact h.2

theorem k_spec (c : Cert) (x : Fin 13) : (c.lines.filter (fun L => x ∈ L)).card ≤ c.k x := by
  have sub : c.lines.filter (fun L => x ∈ L) ⊆
      ((c.skel.filter (fun m => m.testBit x.val)).map maskSet).toFinset := by
    intro L hL
    obtain ⟨hl, xl⟩ := mem_filter.mp hL
    obtain ⟨m, hm, rfl⟩ := mem_lines.mp hl
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨m, ⟨hm, mem_maskSet.mp xl⟩, rfl⟩
  refine (card_le_card sub).trans ((List.toFinset_card_le _).trans ?_)
  simp [Cert.k]

/-- Removal rank: pair lines by their position in the order, longer lines last. -/
def Cert.rank (c : Cert) (L : Finset (Fin 13)) : ℕ :=
  if 3 ≤ L.card then c.order.length + 1
  else c.order.findIdx (fun p => decide (p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2))

theorem rank_pair (c : Cert) {x u : Fin 13} (ne : x ≠ u) : c.rank {x, u} = c.pos x u := by
  have h : ¬ 3 ≤ ({x, u} : Finset (Fin 13)).card := by rw [card_pair ne]; omega
  simp only [Cert.rank, h, ite_false, Cert.pos]
  congr 1
  funext p
  exact decide_eq_decide.mpr (by simp only [mem_insert, mem_singleton])

theorem rank_small (c : Cert) {L : Finset (Fin 13)} (h : L.card < 3) : c.rank L ≤ c.order.length := by
  simp only [Cert.rank, show ¬3 ≤ L.card by omega, ite_false]
  exact List.findIdx_le_length

theorem rank_big (c : Cert) {L : Finset (Fin 13)} (h : 3 ≤ L.card) : c.rank L = c.order.length + 1 := by
  simp [Cert.rank, h]

section Family
variable {c : Cert} {Q : Fam}
  (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
  (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines)
include linear hK

/-- Two points of a line with at most three points form a residual edge. -/
theorem resid_of_mem {M : Finset (Fin 13)} (hm : M ∈ Q) (small : M.card ≤ 3) {a b : Fin 13}
    (ha : a ∈ M) (hb : b ∈ M) (ne : a ≠ b) : c.resid a b := by
  refine ⟨ne, ?_⟩
  cases h : c.joined a b
  · rfl
  · obtain ⟨L, hl, al, bl⟩ := joined_spec h
    rw [← hK] at hl
    obtain ⟨lq, big⟩ := mem_filter.mp hl
    have neq : M ≠ L := fun e => by rw [e] at small; omega
    have := two_le_inter ne ha hb al bl
    have := linear M hm L lq neq
    omega

/-- Lines through `x` other than `{x, y}` that are present when `{x, y}` is removed. -/
theorem star_bound (size : ∀ L ∈ Q, 2 ≤ L.card) {x y : Fin 13} (ne : x ≠ y) (hl : {x, y} ∈ Q) :
    (Q.filter (fun M => M ≠ {x, y} ∧ x ∈ M ∧ c.rank {x, y} ≤ c.rank M)).card + 1 ≤ c.beta x y := by
  set S := Q.filter (fun M => M ≠ {x, y} ∧ x ∈ M ∧ c.rank {x, y} ≤ c.rank M)
  set T := S.filter (fun M => ¬4 ≤ M.card)
  have split : (S.filter (fun M => 4 ≤ M.card)).card + T.card = S.card :=
    card_filter_add_card_filter_not _
  have longB : (S.filter (fun M => 4 ≤ M.card)).card ≤ c.k x := by
    refine le_trans (card_le_card ?_) (k_spec c x)
    intro M hm
    obtain ⟨hs, big⟩ := mem_filter.mp hm
    obtain ⟨mq, _, xm, _⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hK ▸ mem_filter.mpr ⟨mq, big⟩, xm⟩
  have facts : ∀ M ∈ T, M ∈ Q ∧ x ∈ M ∧ y ∉ M ∧ M.card ≤ 3 ∧ c.rank {x, y} ≤ c.rank M := by
    intro M hm
    obtain ⟨hs, small⟩ := mem_filter.mp hm
    obtain ⟨mq, mne, xm, r⟩ := mem_filter.mp hs
    refine ⟨mq, xm, fun ym => ?_, by omega, r⟩
    have two := two_le_inter ne xm ym (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
    have := linear M mq _ hl mne
    omega
  have pt : ∀ M ∈ T, ∀ v ∈ M.erase x, c.resid x v ∧ v ≠ y := by
    intro M hm v hv
    obtain ⟨mq, xm, ym, small, _⟩ := facts M hm
    exact ⟨resid_of_mem linear hK mq small xm (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm,
      fun e => ym (e ▸ mem_of_mem_erase hv)⟩
  set A := (c.later x y).erase y
  set U := A ∪ c.early2 x y
  have yl : y ∈ c.later x y := mem_filter.mpr ⟨mem_univ _, resid_of_mem linear hK hl
    (by rw [card_pair ne]; omega) (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y)) ne,
    le_rfl⟩
  have cardA : A.card + 1 = (c.later x y).card := card_erase_add_one yl
  have cardU : U.card ≤ A.card + (c.early2 x y).card := card_union_le _ _
  have each : ∀ M ∈ T, 2 ≤ ((M.erase x) ∩ U).card + ((M.erase x) ∩ A).card := by
    intro M hm
    obtain ⟨mq, xm, ym, small, r⟩ := facts M hm
    have inA : ∀ v ∈ M.erase x, c.pos x y ≤ c.pos x v → v ∈ A := fun v hv h =>
      mem_erase.mpr ⟨(pt M hm v hv).2, mem_filter.mpr ⟨mem_univ _, (pt M hm v hv).1, h⟩⟩
    have both : ∀ v ∈ M.erase x, v ∈ A → 2 ≤ ((M.erase x) ∩ U).card + ((M.erase x) ∩ A).card := by
      intro v hv va
      have p1 : 0 < ((M.erase x) ∩ U).card :=
        card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, mem_union_left (c.early2 x y) va⟩⟩
      have p2 : 0 < ((M.erase x) ∩ A).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, va⟩⟩
      omega
    by_cases c2 : M.card = 2
    · obtain ⟨v, hv⟩ := card_eq_one.mp (show (M.erase x).card = 1 by rw [card_erase_of_mem xm, c2])
      have vm : v ∈ M.erase x := hv ▸ mem_singleton_self v
      have vx := ne_of_mem_erase vm
      have eq : ({x, v} : Finset (Fin 13)) = M := by
        apply eq_of_subset_of_card_le
        · intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact xm
          · exact (mem_singleton.mp hw) ▸ mem_of_mem_erase vm
        · rw [card_pair vx.symm, c2]
      rw [← eq, rank_pair c ne, rank_pair c vx.symm] at r
      exact both v vm (inA v vm r)
    · have c3 : (M.erase x).card = 2 := by
        rw [card_erase_of_mem xm]; have := size M mq; omega
      obtain ⟨a, b, ab, hab⟩ := card_eq_two.mp c3
      have am : a ∈ M.erase x := hab ▸ mem_insert_self a {b}
      have bm : b ∈ M.erase x := hab ▸ mem_insert_of_mem (mem_singleton_self b)
      by_cases ha : a ∈ A
      · exact both a am ha
      by_cases hb : b ∈ A
      · exact both b bm hb
      have early : ∀ v ∈ M.erase x, v ∉ A → v ∈ c.early x y := fun v hv h =>
        mem_filter.mpr ⟨mem_univ _, (pt M hm v hv).1, not_le.mp (fun le => h (inA v hv le))⟩
      have rab : c.resid a b :=
        resid_of_mem linear hK mq small (mem_of_mem_erase am) (mem_of_mem_erase bm) ab
      have ae : a ∈ c.early2 x y := mem_filter.mpr ⟨early a am ha, b, early b bm hb, rab⟩
      have be : b ∈ c.early2 x y := mem_filter.mpr ⟨early b bm hb, a, early a am ha, resid_comm rab⟩
      have sub : M.erase x ⊆ (M.erase x) ∩ U := by
        rw [hab]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨mem_insert_self _ _, mem_union_right _ ae⟩
        · rw [mem_singleton.mp hw]
          exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_union_right _ be⟩
      have := card_le_card sub
      omega
  have disj : ∀ M ∈ T, ∀ M' ∈ T, M ≠ M' → Disjoint (M.erase x) (M'.erase x) := by
    intro M hm M' hm' ne'
    refine disjoint_left.mpr (fun v hv hv' => ?_)
    have two := two_le_inter (ne_of_mem_erase hv).symm (facts M hm).2.1 (mem_of_mem_erase hv)
      (facts M' hm').2.1 (mem_of_mem_erase hv')
    have := linear M (facts M hm).1 M' (facts M' hm').1 ne'
    omega
  have dU := pieces T (fun M => (M.erase x) ∩ U) U (fun M _ => inter_subset_right)
    (fun M hm M' hm' ne' => (disj M hm M' hm' ne').mono inter_subset_left inter_subset_left)
  have dA := pieces T (fun M => (M.erase x) ∩ A) A (fun M _ => inter_subset_right)
    (fun M hm M' hm' ne' => (disj M hm M' hm' ne').mono inter_subset_left inter_subset_left)
  have s := sum_le_sum each
  rw [sum_add_distrib] at s
  have two : (∑ _M ∈ T, 2) = 2 * T.card := by simp [mul_comm]
  rw [two] at s
  unfold Cert.beta
  omega

end Family

end EFLSK

