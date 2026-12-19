module
public import Mathlib.Combinatorics.SimpleGraph.Tutte
@[expose] public section

/-!
# Van de stelling van Tutte naar een verdeling in paren

Claude Fable 5.2, privé. Voor een eindige graaf `G` op `m` hoekpunten en een budget `k` met `m ≤ 2k`:
als voor elke verwijderde verzameling `S` het aantal oneven componenten van `G - S` hoogstens `|S| + 2k - m` is,
dan zijn de hoekpunten te verdelen in `k` klassen van hoogstens twee, waarbij twee hoekpunten in dezelfde klasse
verbonden zijn. Dit is de tekortvorm van Tutte (Tutte–Berge), afgeleid uit `SimpleGraph.tutte` in Mathlib door
`2k - m` hoekpunten toe te voegen die met alles verbonden zijn.
-/

namespace TutteLean

open SimpleGraph

/-- Het aantal oneven componenten is invariant onder isomorfie. -/
theorem ncard_oddComponents_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have himg : φ.connectedComponentEquiv '' G.oddComponents = H.oddComponents := by
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      show Odd (φ.connectedComponentEquiv d).supp.ncard
      rw [← Set.ncard_congr' (ConnectedComponent.isoEquivSupp φ d)]
      exact hd
    · intro hc
      refine ⟨φ.connectedComponentEquiv.symm c, ?_, by simp⟩
      show Odd (φ.connectedComponentEquiv.symm c).supp.ncard
      rw [Set.ncard_congr' (ConnectedComponent.isoEquivSupp φ (φ.connectedComponentEquiv.symm c))]
      simpa using hc
  rw [← himg, Set.ncard_image_of_injective _ φ.connectedComponentEquiv.injective]

variable {α : Type*}

/-- Het aantal oneven componenten van `G` na verwijdering van de hoekpunten in `S`. -/
noncomputable def oneven (G : SimpleGraph α) (S : Set α) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard

/-- `G` met `d` extra hoekpunten die met elk ander hoekpunt verbonden zijn. -/
def metDummies (G : SimpleGraph α) (d : ℕ) : SimpleGraph (α ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = Sum.inl a → y = Sum.inl b → G.Adj a b
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun a b hy hx => (h b a hx hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem metDummies_adj_inl {G : SimpleGraph α} {d : ℕ} {a b : α} :
    (metDummies G d).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := by
  constructor
  · intro h
    exact h.2 a b rfl rfl
  · intro h
    refine ⟨fun e => G.ne_of_adj h (Sum.inl.inj e), ?_⟩
    intro a' b' ha hb
    rw [← Sum.inl.inj ha, ← Sum.inl.inj hb]
    exact h

theorem metDummies_adj_inr {G : SimpleGraph α} {d : ℕ} {x : α ⊕ Fin d} {j : Fin d}
    (h : x ≠ Sum.inr j) : (metDummies G d).Adj x (Sum.inr j) :=
  ⟨h, fun _ _ _ hb => nomatch hb⟩

section Tutte

variable [Fintype α]

/-- Bevat `u` alle extra hoekpunten, dan is `metDummies G d - u` isomorf met `G - S` voor `S` het deel van `u` in `α`. -/
private noncomputable def isoDelete (G : SimpleGraph α) (d : ℕ) (u : Set (α ⊕ Fin d))
    (hu : ∀ j, Sum.inr j ∈ u) :
    ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).coe ≃g
      ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe := by
  let f : ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).verts →
      ((⊤ : (metDummies G d).Subgraph).deleteVerts u).verts := fun v =>
    ⟨Sum.inl v.1, by
      have hv : v.1 ∉ Sum.inl ⁻¹' u := by simpa [Subgraph.deleteVerts_verts] using v.2
      rw [Subgraph.deleteVerts_verts]
      exact ⟨Set.mem_univ _, hv⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      have hx' : x ∉ u := by simpa [Subgraph.deleteVerts_verts] using hx
      cases x with
      | inl a => exact ⟨⟨a, by rw [Subgraph.deleteVerts_verts]; exact ⟨Set.mem_univ _, hx'⟩⟩, rfl⟩
      | inr j => exact absurd (hu j) hx'
  refine { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }
  intro v w
  have hv : v.1 ∉ Sum.inl ⁻¹' u := by simpa [Subgraph.deleteVerts_verts] using v.2
  have hw : w.1 ∉ Sum.inl ⁻¹' u := by simpa [Subgraph.deleteVerts_verts] using w.2
  change ((⊤ : (metDummies G d).Subgraph).deleteVerts u).Adj (Sum.inl v.1) (Sum.inl w.1) ↔
    ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).Adj v.1 w.1
  rw [Subgraph.deleteVerts_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.top_adj,
    metDummies_adj_inl]
  constructor
  · intro h
    exact ⟨Set.mem_univ _, hv, Set.mem_univ _, hw, h.2.2.2.2⟩
  · intro h
    exact ⟨Set.mem_univ _, hv, Set.mem_univ _, hw, h.2.2.2.2⟩

/-- **Tekortvorm van Tutte.** Is voor elke `S` het aantal oneven componenten van `G - S` hoogstens
`|S| + 2k - m`, dan heeft `G` met `2k - m` universele extra hoekpunten een perfecte koppeling. -/
theorem exists_isPerfectMatching_metDummies (G : SimpleGraph α) (k : ℕ)
    (hm : Fintype.card α ≤ 2 * k)
    (H : ∀ S : Set α, oneven G S + Fintype.card α ≤ S.ncard + 2 * k) :
    ∃ M : (metDummies G (2 * k - Fintype.card α)).Subgraph, M.IsPerfectMatching := by
  classical
  generalize hd : 2 * k - Fintype.card α = d
  rw [tutte]
  intro u
  rw [IsTutteViolator, not_lt]
  by_cases hu : ∀ j : Fin d, Sum.inr j ∈ u
  · have h1 := ncard_oddComponents_iso (isoDelete G d u hu)
    have h2 := H (Sum.inl ⁻¹' u)
    have h3 : (Sum.inl ⁻¹' u).ncard + d ≤ u.ncard := by
      have hsub : Sum.inl '' (Sum.inl ⁻¹' u) ∪ Set.range (Sum.inr : Fin d → α ⊕ Fin d) ⊆ u := by
        rintro x (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
        · exact ha
        · exact hu j
      have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' u))
          (Set.range (Sum.inr : Fin d → α ⊕ Fin d)) := by
        rw [Set.disjoint_left]
        rintro x ⟨a, -, rfl⟩ ⟨j, hj⟩
        exact nomatch hj
      calc (Sum.inl ⁻¹' u).ncard + d
          = (Sum.inl '' (Sum.inl ⁻¹' u)).ncard
              + (Set.range (Sum.inr : Fin d → α ⊕ Fin d)).ncard := by
            rw [Set.ncard_image_of_injective _ Sum.inl_injective, ← Set.image_univ,
              Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin]
        _ = (Sum.inl '' (Sum.inl ⁻¹' u) ∪ Set.range (Sum.inr : Fin d → α ⊕ Fin d)).ncard :=
            (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
        _ ≤ u.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    unfold oneven at h2
    omega
  · obtain ⟨j, hj⟩ := not_forall.1 hu
    have hzmem : Sum.inr j ∈ ((⊤ : (metDummies G d).Subgraph).deleteVerts u).verts := by
      rw [Subgraph.deleteVerts_verts]
      exact ⟨Set.mem_univ _, hj⟩
    have hreach : ∀ v, ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.Reachable v
        ⟨Sum.inr j, hzmem⟩ := by
      intro v
      by_cases hvz : v = ⟨Sum.inr j, hzmem⟩
      · rw [hvz]
      · apply Adj.reachable
        have hv : v.1 ∉ u := by simpa [Subgraph.deleteVerts_verts] using v.2
        change ((⊤ : (metDummies G d).Subgraph).deleteVerts u).Adj v.1 (Sum.inr j)
        rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
        exact ⟨Set.mem_univ _, hv, Set.mem_univ _, hj,
          metDummies_adj_inr (fun e => hvz (Subtype.ext e))⟩
    have hpre : ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.Preconnected :=
      fun v w => (hreach v).trans (hreach w).symm
    have := hpre.subsingleton_connectedComponent
    have hle1 : ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ 1 :=
      Set.ncard_le_one_of_subsingleton _
    by_cases hne : u.Nonempty
    · have hpos : 0 < u.ncard := (Set.ncard_pos (Set.toFinite u)).2 hne
      omega
    · have hodd := odd_ncard_oddComponents
        (G := ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe)
      have hcard : Nat.card ((⊤ : (metDummies G d).Subgraph).deleteVerts u).verts = 2 * k := by
        rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts,
          Set.not_nonempty_iff_eq_empty.1 hne]
        simp [Nat.card_eq_fintype_card]
        omega
      have hnot : ¬ Odd ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.oddComponents.ncard := by
        rw [hodd, hcard]
        simp
      have h01 : ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.oddComponents.ncard = 0 ∨
          ((⊤ : (metDummies G d).Subgraph).deleteVerts u).coe.oddComponents.ncard = 1 := by omega
      rcases h01 with h0 | h1
      · omega
      · exact absurd (by rw [h1]; exact odd_one) hnot

end Tutte

section Kleuring

variable [Fintype α]

/-- Een perfecte koppeling van `metDummies G d`, met `|α| + d = 2k`, geeft een verdeling van `α` in `k` klassen van
hoogstens twee hoekpunten waarin twee verschillende hoekpunten van dezelfde klasse verbonden zijn. -/
theorem exists_paarkleuring_of_isPerfectMatching (G : SimpleGraph α) (k d : ℕ)
    (hcard : Fintype.card α + d = 2 * k)
    (M : (metDummies G d).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ c : α → Fin k, (∀ a b, a ≠ b → c a = c b → G.Adj a b) ∧
      ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e := by
  classical
  have hex : ∀ v : α ⊕ Fin d, ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w :=
    fun v => hM.1 (hM.2 v)
  choose σ hσ hσu using hex
  have hinv : ∀ v, σ (σ v) = v := fun v => (hσu (σ v) v (hσ v).symm).symm
  have hne : ∀ v, σ v ≠ v := fun v h => (M.adj_sub (hσ v)).ne h.symm
  have hσinj : Function.Injective σ := fun v w h => by rw [← hinv v, ← hinv w, h]
  let e : (α ⊕ Fin d) ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by simp [hcard])
  have hene : ∀ v, e (σ v) ≠ e v := fun v h => hne v (e.injective h)
  let Rep : Finset (α ⊕ Fin d) := Finset.univ.filter (fun v => e v < e (σ v))
  have hRep : Rep.card = k := by
    have hbij : Rep.card = (Finset.univ.filter (fun v => ¬ e v < e (σ v))).card := by
      apply Finset.card_bij (fun v _ => σ v)
      · intro v hv
        have hv' : e v < e (σ v) := (Finset.mem_filter.1 hv).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hinv v]
        exact not_lt.2 hv'.le
      · intro v _ w _ h
        exact hσinj h
      · intro w hw
        have hw' : ¬ e w < e (σ w) := (Finset.mem_filter.1 hw).2
        refine ⟨σ w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hinv w⟩
        rw [hinv w]
        exact lt_of_le_of_ne (not_lt.1 hw') (hene w)
    have hall : (Finset.univ : Finset (α ⊕ Fin d)).card = 2 * k := by
      rw [Finset.card_univ]
      simp [hcard]
    have hsplit : Rep.card + (Finset.univ.filter (fun v => ¬ e v < e (σ v))).card =
        (Finset.univ : Finset (α ⊕ Fin d)).card :=
      Finset.card_filter_add_card_filter_not _
    rw [← hbij, hall] at hsplit
    omega
  let rep : α ⊕ Fin d → α ⊕ Fin d := fun v => if e v < e (σ v) then v else σ v
  have hrepmem : ∀ v, rep v ∈ Rep := by
    intro v
    by_cases h : e v < e (σ v)
    · simp only [rep, ite_eq_left h]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · simp only [rep, ite_eq_right h]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hinv v]
      exact lt_of_le_of_ne (not_lt.1 h) (hene v)
  have hrepeq : ∀ v w, rep v = rep w → w = v ∨ w = σ v := by
    intro v w h
    by_cases hv : e v < e (σ v) <;> by_cases hw : e w < e (σ w)
    · simp only [rep, ite_eq_left hv, ite_eq_left hw] at h
      exact Or.inl h.symm
    · simp only [rep, ite_eq_left hv, ite_eq_right hw] at h
      right
      rw [h, hinv w]
    · simp only [rep, ite_eq_right hv, ite_eq_left hw] at h
      exact Or.inr h.symm
    · simp only [rep, ite_eq_right hv, ite_eq_right hw] at h
      exact Or.inl (hσinj h).symm
  let c : α → Fin k := fun a => Rep.equivFinOfCardEq hRep ⟨rep (Sum.inl a), hrepmem _⟩
  have hc : ∀ a b, c a = c b → (Sum.inl b : α ⊕ Fin d) = Sum.inl a ∨ Sum.inl b = σ (Sum.inl a) := by
    intro a b h
    have h' := (Rep.equivFinOfCardEq hRep).injective h
    exact hrepeq _ _ (congrArg Subtype.val h')
  refine ⟨c, ?_, ?_⟩
  · intro a b hab h
    rcases hc a b h with h1 | h1
    · exact absurd (Sum.inl.inj h1).symm hab
    · have hadj := M.adj_sub (hσ (Sum.inl a))
      rw [← h1] at hadj
      exact metDummies_adj_inl.1 hadj
  · intro a b e' hab hae
    rcases hc a b hab with h1 | h1
    · exact Or.inl (Sum.inl.inj h1).symm
    · rcases hc a e' hae with h2 | h2
      · exact Or.inr (Or.inl (Sum.inl.inj h2).symm)
      · exact Or.inr (Or.inr (Sum.inl.inj (h1.trans h2.symm)))

/-- **Van oneven componenten naar een verdeling in paren.** Zij `G` een eindige graaf op `m ≤ 2k` hoekpunten.
Is voor elke verwijderde verzameling `S` het aantal oneven componenten van `G - S` plus `m` hoogstens `|S| + 2k`,
dan is er een kleuring met `k` kleuren waarin elke kleur hoogstens twee keer voorkomt en twee verschillende
hoekpunten met dezelfde kleur verbonden zijn. -/
theorem exists_paarkleuring (G : SimpleGraph α) (k : ℕ) (hm : Fintype.card α ≤ 2 * k)
    (H : ∀ S : Set α, oneven G S + Fintype.card α ≤ S.ncard + 2 * k) :
    ∃ c : α → Fin k, (∀ a b, a ≠ b → c a = c b → G.Adj a b) ∧
      ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_metDummies G k hm H
  exact exists_paarkleuring_of_isPerfectMatching G k _ (by omega) M hM

end Kleuring

end TutteLean

