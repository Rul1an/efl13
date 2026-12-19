module
public import EFL13.SkFrame
public import EFL13.SkNormalDisj
public import EFL13.SkNFStar1
public import EFL13.SkNFStar2
public import EFL13.SkNFStar3
public import EFL13.SkNFStar4
public import EFL13.SkQ3Data
public import EFL13.SkQ5Data
@[expose] public section

/-! Two fives with three, four or five quads, for every number of triples (Lemma A* and A′). -/
namespace EFLSK
open Finset EFLF3

theorem nfCerts_star : ∀ c ∈ nfCerts, c.StarCheck := by
  intro c hc
  simp only [nfCerts, List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  exacts [nfCerts1_star c h, nfCerts2_star c h, nfCerts3_star c h, nfCerts4_star c h]

theorem q3_lookup : ∀ m ∈ nfCand, ∃ r ∈ q3Rules, r.cert.skel = nfBase ++ [m] := by decide +kernel

theorem q3Disj_lines : q3Disj.lines = ({F1, G2} : Fam) ∪ {H1, H2, H3} := by decide +kernel

theorem q5_lookup : ∀ m1 ∈ nfCand, ∀ m2 ∈ nfCand, (maskSet m1 ∩ maskSet m2).card ≤ 1 → m1 ≠ m2 →
    ∀ m3 ∈ nfCand, (maskSet m1 ∩ maskSet m3).card ≤ 1 → (maskSet m2 ∩ maskSet m3).card ≤ 1 →
      m1 ≠ m3 → m2 ≠ m3 → ∃ c ∈ q5Certs, c.skel.take 4 = nfBase ∧ (c.skel.drop 4).Perm [m1, m2, m3] := by
  decide +kernel

/-- Two fives and four quads, every number of triples. -/
theorem two_fives_four_quads_all (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 4) : Degenerate 12 Q := by
  obtain ⟨e, c, hc, skel, _⟩ := q4_skeleton linear cap fives quads
  exact star_transport c (nfCerts_star c hc) Q size linear e skel

/-- Two fives and three quads, every number of triples: A* on 26 normal-form skeletons, A′ with
bundle point 12 on the four of the seventh orbit. -/
theorem two_fives_three_quads (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 3) : Degenerate 12 Q := by
  by_cases meet : ∀ A ∈ Q, ∀ B ∈ Q, A.card = 5 → B.card = 5 → A ≠ B → (A ∩ B).Nonempty
  · obtain ⟨e, h5, hk1, hk2⟩ := normal_form_meet linear fives (by omega) (Or.inr meet)
    set P := (Q.filter (fun L => L.card = 4)).image (·.image e)
    have cP : P.card = 3 := by rw [card_image_of_injective _ (image_injective e.injective), quads]
    have k21 : K2 ∈ P.erase K1 := mem_erase.mpr ⟨by decide, hk2⟩
    obtain ⟨X, hX⟩ := card_eq_one.mp
      (show ((P.erase K1).erase K2).card = 1 by rw [card_erase_of_mem k21, card_erase_of_mem hk1, cP])
    have hP : P = {K1, K2, X} := by rw [← hX, insert_erase k21, insert_erase hk1]
    have xm := mem_erase.mp (hX ▸ mem_singleton_self X)
    obtain ⟨m, hm, rfl⟩ := frame_cand linear h5 hk1 hk2 (mem_of_mem_erase xm.2) (mem_erase.mp xm.2).1 xm.1
    obtain ⟨r, hr, hs⟩ := q3_lookup m hm
    have lines : r.cert.lines = {F1, F2} ∪ P := by
      rw [hP]
      ext L
      simp only [Cert.lines, hs, List.map_append, nfBase_map, List.mem_toFinset, List.mem_append,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, mem_union, mem_insert, mem_singleton]
      tauto
    exact rule_transport r (q3Rules_ok r hr) Q size linear e ((frame_skel cap h5).trans lines.symm)
  · obtain ⟨A, qA, B, qB, cA, cB, nAB, h⟩ := by simpa only [not_forall, exists_prop] using meet
    obtain ⟨e, h5, hq⟩ := normal_form_disj3 linear fives quads ⟨A, qA, B, qB, cA, cB, nAB, h⟩
    exact star_transport q3Disj q3Disj_star Q size linear e
      ((frame_skel cap h5).trans (by rw [hq, q3Disj_lines]))

/-- Two fives and five quads, every number of triples. -/
theorem two_fives_five_quads (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (fives : (Q.filter (fun L => L.card = 5)).card = 2)
    (quads : (Q.filter (fun L => L.card = 4)).card = 5) : Degenerate 12 Q := by
  obtain ⟨e, h5, hk1, hk2⟩ := normal_form_meet linear fives (by omega) (Or.inl (by omega))
  set P := (Q.filter (fun L => L.card = 4)).image (·.image e)
  have cP : P.card = 5 := by rw [card_image_of_injective _ (image_injective e.injective), quads]
  have k21 : K2 ∈ P.erase K1 := mem_erase.mpr ⟨by decide, hk2⟩
  obtain ⟨X, Y, W, nXY, nXW, nYW, hR⟩ := card_eq_three.mp
    (show ((P.erase K1).erase K2).card = 3 by rw [card_erase_of_mem k21, card_erase_of_mem hk1, cP])
  have hP : P = insert K1 (insert K2 {X, Y, W}) := by rw [← hR, insert_erase k21, insert_erase hk1]
  have mem : ∀ Z ∈ ({X, Y, W} : Fam), Z ∈ P ∧ Z ≠ K1 ∧ Z ≠ K2 := fun Z hZ => by
    have := mem_erase.mp (hR ▸ hZ)
    exact ⟨mem_of_mem_erase this.2, (mem_erase.mp this.2).1, this.1⟩
  have cand := fun Z (hZ : Z ∈ ({X, Y, W} : Fam)) => frame_cand linear h5 hk1 hk2 (mem Z hZ).1 (mem Z hZ).2.1
    (mem Z hZ).2.2
  have lin := fun Z (hZ : Z ∈ ({X, Y, W} : Fam)) Z' (hZ' : Z' ∈ ({X, Y, W} : Fam)) (ne : Z ≠ Z') =>
    image_linear (e := e) linear Z (image_mem (p := fun n => n = 4) (mem Z hZ).1).1 Z'
      (image_mem (p := fun n => n = 4) (mem Z' hZ').1).1 ne
  obtain ⟨m1, h1, rfl⟩ := cand X (by simp)
  obtain ⟨m2, h2, rfl⟩ := cand Y (by simp)
  obtain ⟨m3, h3, rfl⟩ := cand W (by simp)
  obtain ⟨c, hc, ht, hd⟩ := q5_lookup m1 h1 m2 h2 (lin _ (by simp) _ (by simp) nXY) (fun h => nXY (h ▸ rfl))
    m3 h3 (lin _ (by simp) _ (by simp) nXW) (lin _ (by simp) _ (by simp) nYW) (fun h => nXW (h ▸ rfl))
    (fun h => nYW (h ▸ rfl))
  have hsk : c.skel = nfBase ++ c.skel.drop 4 := by rw [← ht, List.take_append_drop]
  have lines : c.lines = {F1, F2} ∪ P := by
    rw [hP]
    ext L
    have hm : L ∈ (c.skel.drop 4).map maskSet ↔ L ∈ [maskSet m1, maskSet m2, maskSet m3] :=
      (hd.map maskSet).mem_iff
    simp only [Cert.lines, List.mem_toFinset]
    rw [hsk, List.map_append, List.mem_append, hm, nfBase_map]
    simp only [List.mem_cons, List.not_mem_nil, mem_union, mem_insert, mem_singleton, or_false]
    tauto
  exact star_transport c (q5Certs_star c hc) Q size linear e ((frame_skel cap h5).trans lines.symm)

end EFLSK

#check @EFLSK.two_fives_four_quads_all
#check @EFLSK.two_fives_three_quads
#check @EFLSK.two_fives_five_quads
