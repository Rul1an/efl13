module
public import EFL13.BoundedKruising
@[expose] public section

/-!
# Het koppelingslemma voor een lijnenfamilie

Een eindige lineaire familie `F` van lijnen met hoogstens `r ≥ 4` punten, puntgraden hoogstens `k`,
`k ≥ r(r-1) + 1` en `|F| ≤ 2k` heeft een verdeling in `k` klassen van hoogstens twee disjuncte lijnen, behalve
mogelijk als `|F| = 2k` en een lijn alle andere snijdt. Die uitzondering staat als hypothese `hU` in de stelling.
-/

namespace TutteLean

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- De disjunctiegraaf van een familie lijnen: twee verschillende lijnen zijn verbonden als ze disjunct zijn. -/
def disj (F : Finset (Finset V)) : SimpleGraph F where
  Adj a b := a ≠ b ∧ Disjoint a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Na verwijdering van een verzameling `S` lijnen vormen de overige lijnen een lijnstelsel. -/
theorem stelsel_rest (F : Finset (Finset V)) (r k : ℕ) (lin : EFLResearch.LinearOn F)
    (rank : ∀ a ∈ F, a.card ≤ r) (hdeg : ∀ x, EFLResearch.deg F x ≤ k) (S : Set F)
    [Fintype ((⊤ : (disj F).Subgraph).deleteVerts S).verts] :
    Stelsel ((⊤ : (disj F).Subgraph).deleteVerts S).coe
      (fun v : ((⊤ : (disj F).Subgraph).deleteVerts S).verts => (v.1.1 : Finset V)) r k where
  inj := fun v w h => Subtype.ext (Subtype.ext h)
  adj := by
    intro v w
    have hv : v.1 ∉ S := by simpa [Subgraph.deleteVerts_verts] using v.2
    have hw : w.1 ∉ S := by simpa [Subgraph.deleteVerts_verts] using w.2
    constructor
    · intro h
      have h' : ((⊤ : (disj F).Subgraph).deleteVerts S).Adj v.1 w.1 := h
      rw [Subgraph.deleteVerts_adj, Subgraph.top_adj] at h'
      obtain ⟨-, -, -, -, hne, hd⟩ := h'
      exact ⟨fun e => hne (congrArg Subtype.val e), hd⟩
    · rintro ⟨hne, hd⟩
      change ((⊤ : (disj F).Subgraph).deleteVerts S).Adj v.1 w.1
      rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
      exact ⟨Set.mem_univ _, hv, Set.mem_univ _, hw, fun e => hne (Subtype.ext e), hd⟩
  lin := by
    intro v w hne x y hxv hxw hyv hyw
    have hne' : (v.1.1 : Finset V) ≠ w.1.1 := fun e => hne (Subtype.ext (Subtype.ext e))
    exact lin _ v.1.2 _ w.1.2 hne' hxv hxw hyv hyw
  rang := fun v => rank _ v.1.2
  graad := by
    intro x
    refine le_trans ?_ (hdeg x)
    unfold EFLResearch.deg
    apply Finset.card_le_card_of_injOn (fun v => (v.1.1 : Finset V))
    · intro v hv
      exact Finset.mem_filter.2 ⟨v.1.2, (Finset.mem_filter.1 hv).2⟩
    · intro v _ w _ e
      exact Subtype.ext (Subtype.ext e)

/-- **De Tutte–Berge-voorwaarde voor de disjunctiegraaf.** Voor elke verzameling `S` verwijderde lijnen is het
aantal oneven componenten van de rest hoogstens `|S| + 2k - |F|`. -/
theorem tb_disj (F : Finset (Finset V)) (r k : ℕ) (hr : 4 ≤ r) (lin : EFLResearch.LinearOn F)
    (rank : ∀ a ∈ F, a.card ≤ r) (hdeg : ∀ x, EFLResearch.deg F x ≤ k)
    (hQ : r * (r - 1) + 1 ≤ k) (hm : F.card ≤ 2 * k)
    (hU : F.card = 2 * k → ∀ a ∈ F, ∃ b ∈ F, b ≠ a ∧ Disjoint a b) (S : Set F) :
    oneven (disj F) S + Fintype.card F ≤ S.ncard + 2 * k := by
  classical
  apply tb_of_add_le
  have : Fintype ((⊤ : (disj F).Subgraph).deleteVerts S).verts := Fintype.ofFinite _
  have st := stelsel_rest F r k lin rank hdeg S
  have hc := rest_add_ncard (disj F) S
  have hcF : Fintype.card F = F.card := Fintype.card_coe F
  have hR : rest (disj F) S = Fintype.card ((⊤ : (disj F).Subgraph).deleteVerts S).verts :=
    Nat.card_eq_fintype_card
  have h := st.oneven_add_card_le hr hQ (by omega) (by
    intro hR2k v
    refine exists_adj_rest (disj F) S k (by omega) ?_ (by omega) v
    intro _ a
    obtain ⟨b, hb, hne, hd⟩ := hU (by omega) a.1 a.2
    exact ⟨⟨b, hb⟩, fun e => hne (congrArg Subtype.val e).symm, hd⟩)
  unfold oneven
  rw [hR]
  exact h

/-- **Koppelingslemma.** Een kleuring met `k` kleuren waarin gelijkgekleurde lijnen disjunct zijn en geen kleur
drie keer voorkomt. -/
theorem koppelingslemma (F : Finset (Finset V)) (r k : ℕ) (hr : 4 ≤ r)
    (lin : EFLResearch.LinearOn F) (rank : ∀ a ∈ F, a.card ≤ r)
    (hdeg : ∀ x, EFLResearch.deg F x ≤ k) (hQ : r * (r - 1) + 1 ≤ k) (hm : F.card ≤ 2 * k)
    (hU : F.card = 2 * k → ∀ a ∈ F, ∃ b ∈ F, b ≠ a ∧ Disjoint a b) :
    ∃ c : Finset V → ℕ, (∀ a ∈ F, c a < k) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → c a = c b → Disjoint a b) ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e := by
  classical
  have hcF : Fintype.card F = F.card := Fintype.card_coe F
  obtain ⟨c, hc1, hc2⟩ := exists_paarkleuring (disj F) k (by omega)
    (fun S => tb_disj F r k hr lin rank hdeg hQ hm hU S)
  refine ⟨fun a => if h : a ∈ F then (c ⟨a, h⟩ : ℕ) else 0, ?_, ?_, ?_⟩
  · intro a ha
    simp only [dite_eq_left ha]
    exact (c ⟨a, ha⟩).2
  · intro a ha b hb hab heq
    simp only [dite_eq_left ha, dite_eq_left hb] at heq
    exact (hc1 ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e)) (Fin.ext heq)).2
  · intro a ha b hb e he h1 h2
    simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left he] at h1 h2
    rcases hc2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨e, he⟩ (Fin.ext h1) (Fin.ext h2) with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))

/-- Dezelfde kleuring in de vorm van een lijnkleuring: lijnen met een gemeenschappelijk punt verschillen. -/
theorem lijnkleuring (F : Finset (Finset V)) (r k : ℕ) (hr : 4 ≤ r)
    (lin : EFLResearch.LinearOn F) (rank : ∀ a ∈ F, a.card ≤ r)
    (hdeg : ∀ x, EFLResearch.deg F x ≤ k) (hQ : r * (r - 1) + 1 ≤ k) (hm : F.card ≤ 2 * k)
    (hU : F.card = 2 * k → ∀ a ∈ F, ∃ b ∈ F, b ≠ a ∧ Disjoint a b) :
    ∃ c : Finset V → ℕ, (∀ a ∈ F, c a < k) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨c, h1, h2, -⟩ := koppelingslemma F r k hr lin rank hdeg hQ hm hU
  refine ⟨c, h1, ?_⟩
  intro a ha b hb hab hne heq
  exact hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.1 (h2 a ha b hb hab heq))

end TutteLean

