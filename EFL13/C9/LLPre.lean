module
public import EFL13.LLExt
@[expose] public section

/-!
# Extension with precoloured cross pairs (Stelling 3, pre-matching)

`extend_pre`: besides the precoloured lines `Hp F L` (colours `c0`), a set `Pr` of cross
pairs carries colours `cp`. If all these colours are proper and every remaining cross pair has a
list `univ \ (colsP a ∪ colsP x)` of at least `max (degL (E \ Pr) a) (degR (E \ Pr) x)` colours,
the colouring extends to all lines. With `P = ∅` this is `extend`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

/-- Colours at `p` of precoloured lines and of precoloured cross pairs. -/
def colsP (F : Finset Line) (L : Line) (c0 : Line → Fin 13) (Pr : Finset (P × P))
    (cp : P × P → Fin 13) (p : P) : Finset (Fin 13) :=
  cols F L c0 p ∪ (Pr.filter (fun e => e.1 = p ∨ e.2 = p)).image cp

theorem extend_pre (g : Space F) (hL : L ∈ F) (c0 : Line → Fin 13)
    (Pr : Finset (P × P)) (cp : P × P → Fin 13)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (properP : ∀ e ∈ Pr, ∀ f ∈ Pr, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cp e ≠ cp f)
    (mixed : ∀ e ∈ Pr, ∀ M ∈ Hp F L, (e.1 ∈ M ∨ e.2 ∈ M) → c0 M ≠ cp e)
    (lists : ∀ e ∈ E F L \ Pr, max (BKW.degL (E F L \ Pr) e.1) (BKW.degR (E F L \ Pr) e.2) ≤
      (univ \ (colsP F L c0 Pr cp e.1 ∪ colsP F L c0 Pr cp e.2)).card) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  classical
  obtain ⟨col, hcL, hcp⟩ := BKW.list_edge_colouring (E F L \ Pr)
    (fun e => univ \ (colsP F L c0 Pr cp e.1 ∪ colsP F L c0 Pr cp e.2)) lists
  let cr : P × P → Fin 13 := fun e => if e ∈ Pr then cp e else col e
  have hc0 : ∀ M ∈ Hp F L, ∀ p ∈ M, c0 M ∈ colsP F L c0 Pr cp p := fun M hM p hp =>
    mem_union_left _ (mem_image_of_mem _ (mem_thru.2 ⟨hM, hp⟩))
  have hcpP : ∀ e ∈ Pr, ∀ p, (e.1 = p ∨ e.2 = p) → cp e ∈ colsP F L c0 Pr cp p :=
    fun e he p hp => mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨he, hp⟩))
  have away : ∀ e ∈ E F L \ Pr, ∀ p, (e.1 = p ∨ e.2 = p) → ∀ z ∈ colsP F L c0 Pr cp p,
      col e ≠ z := by
    intro e he p hp z hz h
    have := (mem_sdiff.1 (hcL e he)).2
    rcases hp with hp | hp
    · exact this (mem_union_left _ (hp ▸ h ▸ hz))
    · exact this (mem_union_right _ (hp ▸ h ▸ hz))
  refine ⟨fun M => if M.val ∈ Hp F L then c0 M.val
      else cr (pick (M.val ∩ L), pick (M.val \ L)), ?_⟩
  rintro ⟨M, hM⟩ ⟨N, hN⟩ ne ⟨x, xM, xN⟩
  change x ∈ M at xM
  change x ∈ N at xN
  have ne' : M ≠ N := fun e => ne (Subtype.ext e)
  /- a precoloured line against a cross pair through a common point -/
  have hpCross : ∀ K ∈ Hp F L, ∀ e ∈ E F L, ∀ p ∈ K, (e.1 = p ∨ e.2 = p) → c0 K ≠ cr e := by
    intro K hK e he p pK hp h
    by_cases eP : e ∈ Pr
    · simp only [cr, eP, ↓reduceIte] at h
      rcases hp with hp | hp
      · exact mixed e eP K hK (Or.inl (hp ▸ pK)) h
      · exact mixed e eP K hK (Or.inr (hp ▸ pK)) h
    · simp only [cr, eP, ↓reduceIte] at h
      exact away e (mem_sdiff.2 ⟨he, eP⟩) p hp (c0 K) (hc0 K hK p pK) h.symm
  by_cases a : M ∈ Hp F L <;> by_cases b : N ∈ Hp F L <;> simp only [a, b, ↓reduceIte]
  · exact proper M a N b ne' (not_disjoint_iff.2 ⟨x, xM, xN⟩)
  · obtain ⟨-, -, eqN, hE⟩ := cross_of_not_hp g hL hN b
    rw [eqN] at xN
    refine hpCross M a _ hE x xM ?_
    rcases mem_insert.1 xN with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_singleton.1 h).symm
  · obtain ⟨-, -, eqM, hE⟩ := cross_of_not_hp g hL hM a
    rw [eqM] at xM
    refine fun h => hpCross N b _ hE x xN ?_ h.symm
    rcases mem_insert.1 xM with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_singleton.1 h).symm
  · obtain ⟨aL, yL, eqM, hEM⟩ := cross_of_not_hp g hL hM a
    obtain ⟨bL, zL, eqN, hEN⟩ := cross_of_not_hp g hL hN b
    set e := (pick (M ∩ L), pick (M \ L))
    set f := (pick (N ∩ L), pick (N \ L))
    have ef : e ≠ f := by
      intro h; apply ne'; rw [eqM, eqN]; simp only [e, f] at h
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    have adj : e.1 = f.1 ∨ e.2 = f.2 := by
      rw [eqM] at xM
      rw [eqN] at xN
      rcases mem_insert.1 xM with h1 | h1 <;> rcases mem_insert.1 xN with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · rw [mem_singleton.1 h2] at h1; exact absurd (h1 ▸ aL) zL
      · rw [mem_singleton.1 h1] at h2; exact absurd (h2 ▸ bL) yL
      · exact Or.inr ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
    by_cases eP : e ∈ Pr <;> by_cases fP : f ∈ Pr
    · simp only [cr, eP, fP, ↓reduceIte]; exact properP e eP f fP ef adj
    · simp only [cr, eP, fP, ↓reduceIte]
      intro h
      rcases adj with h1 | h1
      · exact away f (mem_sdiff.2 ⟨hEN, fP⟩) e.1 (Or.inl h1.symm) (cp e)
          (hcpP e eP e.1 (Or.inl rfl)) h.symm
      · exact away f (mem_sdiff.2 ⟨hEN, fP⟩) e.2 (Or.inr h1.symm) (cp e)
          (hcpP e eP e.2 (Or.inr rfl)) h.symm
    · simp only [cr, eP, fP, ↓reduceIte]
      intro h
      rcases adj with h1 | h1
      · exact away e (mem_sdiff.2 ⟨hEM, eP⟩) f.1 (Or.inl h1) (cp f)
          (hcpP f fP f.1 (Or.inl rfl)) h
      · exact away e (mem_sdiff.2 ⟨hEM, eP⟩) f.2 (Or.inr h1) (cp f)
          (hcpP f fP f.2 (Or.inr rfl)) h
    · simp only [cr, eP, fP, ↓reduceIte]
      exact hcp e (mem_sdiff.2 ⟨hEM, eP⟩) f (mem_sdiff.2 ⟨hEN, fP⟩) ef adj

end LL

