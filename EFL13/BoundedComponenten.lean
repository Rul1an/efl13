module
import Mathlib.Algebra.BigOperators.Ring.Finset
public import EFL13.BoundedDeficientie
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Tellingen op componenten die de voorwaarde van `exists_paarkleuring` geven

Voor de graaf `G - S` met `R` hoekpunten, `o` oneven componenten en `t` geïsoleerde hoekpunten:
`o ≤ R`, `o ≡ R (mod 2)`, `3·o ≤ R + 2t`, en `o ≤ t + 1` als alle niet-geïsoleerde hoekpunten samenhangen.
Elk geeft een voldoende voorwaarde voor de ongelijkheid `o + m ≤ |S| + 2k` (de Tutte–Berge-voorwaarde).
-/

namespace TutteLean

open SimpleGraph

section Algemeen

variable {β : Type*} [Finite β] (H : SimpleGraph β)

/-- De hoekpunten zonder buren. -/
def geisoleerd : Set β := {v | ∀ w, ¬ H.Adj v w}

theorem ncard_oddComponents_le : H.oddComponents.ncard ≤ Nat.card β :=
  (Set.ncard_le_card _).trans
    (Nat.card_le_card_of_surjective H.connectedComponentMk (fun c => c.exists_rep))

/-- Een component met precies één hoekpunt bestaat uit een geïsoleerd hoekpunt. -/
theorem singletons_subset :
    {c : H.ConnectedComponent | c.supp.ncard = 1} ⊆ H.connectedComponentMk '' geisoleerd H := by
  intro c hc
  obtain ⟨v, rfl⟩ := c.exists_rep
  refine ⟨v, ?_, rfl⟩
  intro w hw
  have hv : v ∈ (H.connectedComponentMk v).supp := (ConnectedComponent.mem_supp_iff _ _).2 rfl
  have hw' : w ∈ (H.connectedComponentMk v).supp :=
    (ConnectedComponent.mem_supp_iff _ _).2 (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm
  have h2 : 1 < (H.connectedComponentMk v).supp.ncard :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).2 ⟨v, w, hv, hw', H.ne_of_adj hw⟩
  have hc' : (H.connectedComponentMk v).supp.ncard = 1 := hc
  omega

theorem ncard_singletons_le :
    {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard ≤ (geisoleerd H).ncard :=
  (Set.ncard_le_ncard (singletons_subset H) (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))

omit [Finite β] in
/-- De hoekpunten van een component, als eindige verzameling geteld. -/
theorem card_filter_mk [Fintype β] (c : H.ConnectedComponent)
    [DecidablePred fun v => H.connectedComponentMk v = c] :
    (Finset.univ.filter fun v => H.connectedComponentMk v = c).card = c.supp.ncard := by
  have hset : c.supp = ↑(Finset.univ.filter fun v => H.connectedComponentMk v = c) := by
    ext v
    simp [ConnectedComponent.mem_supp_iff]
  rw [hset, Set.ncard_coe_finset]

/-- De componenten verdelen de hoekpunten. -/
theorem card_eq_sum_supp [Fintype H.ConnectedComponent] :
    Nat.card β = ∑ c : H.ConnectedComponent, c.supp.ncard := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
      (fun v _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  exact Finset.sum_congr rfl (fun c _ => card_filter_mk H c)

/-- Telling met een uitgezonderde verzameling `D` van componenten: een oneven component buiten `D` die geen enkel
punt is heeft minstens drie hoekpunten. -/
theorem three_mul_ncard_oddComponents_add_sum_le (D : Finset H.ConnectedComponent) :
    3 * H.oddComponents.ncard + ∑ c ∈ D, c.supp.ncard ≤
      Nat.card β + 2 * {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard
        + 3 * (D.filter fun c => Odd c.supp.ncard).card := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum := card_eq_sum_supp H
  let O : Finset H.ConnectedComponent := Finset.univ.filter (fun c => Odd c.supp.ncard)
  let T : Finset H.ConnectedComponent := Finset.univ.filter (fun c => c.supp.ncard = 1)
  let O' : Finset H.ConnectedComponent := (Finset.univ \ D).filter (fun c => Odd c.supp.ncard)
  have hO : H.oddComponents.ncard = O.card := by
    have hset : H.oddComponents = ↑O := by
      ext c
      simp [O, SimpleGraph.oddComponents]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hset, Set.ncard_coe_finset]
  have hT : {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard = T.card := by
    have hset : {c : H.ConnectedComponent | c.supp.ncard = 1} = ↑T := by
      ext c
      simp [T]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hset, Set.ncard_coe_finset]
  have hsplit : O.card ≤ (D.filter fun c => Odd c.supp.ncard).card + O'.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro c hc
    have hodd : Odd c.supp.ncard := (Finset.mem_filter.1 hc).2
    by_cases hD : c ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hD, hodd⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hD⟩, hodd⟩)
  have hpt : ∀ c ∈ O', 3 ≤ c.supp.ncard + 2 * (if c.supp.ncard = 1 then 1 else 0) := by
    intro c hc
    have hodd : Odd c.supp.ncard := (Finset.mem_filter.1 hc).2
    by_cases h1 : c.supp.ncard = 1
    · simp [h1]
    · rw [ite_eq_right h1]
      obtain ⟨j, hj⟩ := hodd
      omega
  have h3 : 3 * O'.card ≤ ∑ c ∈ O', (c.supp.ncard + 2 * (if c.supp.ncard = 1 then 1 else 0)) := by
    calc 3 * O'.card = ∑ _c ∈ O', 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hpt
  have h4 : ∑ c ∈ O', c.supp.ncard ≤ ∑ c ∈ Finset.univ \ D, c.supp.ncard :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h5 : ∑ c ∈ O', (if c.supp.ncard = 1 then 1 else 0) ≤ T.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card
      (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩)
  have h6 : ∑ c ∈ Finset.univ \ D, c.supp.ncard + ∑ c ∈ D, c.supp.ncard
      = ∑ c : H.ConnectedComponent, c.supp.ncard := Finset.sum_sdiff (Finset.subset_univ D)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  rw [hO, hT, hsum]
  omega

/-- Een oneven component die geen enkel punt is heeft minstens drie hoekpunten. -/
theorem three_mul_ncard_oddComponents_le :
    3 * H.oddComponents.ncard ≤
      Nat.card β + 2 * {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard := by
  have h := three_mul_ncard_oddComponents_add_sum_le H ∅
  rw [Finset.sum_empty, Finset.filter_empty, Finset.card_empty] at h
  omega

/-- Een even component mag van de telling worden afgetrokken. -/
theorem three_mul_odd_add_even_le (c₀ : H.ConnectedComponent) (h₀ : ¬ Odd c₀.supp.ncard) :
    3 * H.oddComponents.ncard + c₀.supp.ncard ≤
      Nat.card β + 2 * {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard := by
  have h := three_mul_ncard_oddComponents_add_sum_le H {c₀}
  rw [Finset.sum_singleton, Finset.filter_singleton, ite_eq_right h₀, Finset.card_empty] at h
  omega

/-- Twee verschillende componenten uitgezonderd. -/
theorem three_mul_odd_add_pair_le {cA cB : H.ConnectedComponent} (hne : cA ≠ cB) :
    3 * H.oddComponents.ncard + cA.supp.ncard + cB.supp.ncard ≤
      Nat.card β + 2 * {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard + 6 := by
  classical
  have h := three_mul_ncard_oddComponents_add_sum_le H {cA, cB}
  rw [Finset.sum_pair hne] at h
  have h2 : (({cA, cB} : Finset H.ConnectedComponent).filter fun c => Odd c.supp.ncard).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hne])
  omega

/-- Twee verschillende componenten uitgezonderd, waarvan de eerste even is. -/
theorem three_mul_odd_add_pair_le_of_even {cA cB : H.ConnectedComponent} (hne : cA ≠ cB)
    (hA : ¬ Odd cA.supp.ncard) :
    3 * H.oddComponents.ncard + cA.supp.ncard + cB.supp.ncard ≤
      Nat.card β + 2 * {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard + 3 := by
  classical
  have h := three_mul_ncard_oddComponents_add_sum_le H {cA, cB}
  rw [Finset.sum_pair hne] at h
  have h2 : (({cA, cB} : Finset H.ConnectedComponent).filter fun c => Odd c.supp.ncard).card ≤ 1 := by
    refine (Finset.card_le_card (t := {cB}) ?_).trans (by rw [Finset.card_singleton])
    intro c hc
    obtain ⟨hmem, hodd⟩ := Finset.mem_filter.1 hc
    rcases Finset.mem_insert.1 hmem with rfl | hmem
    · exact absurd hodd hA
    · exact hmem
  omega

/-- De componenten van één punt liggen buiten twee componenten die zelf geen enkel punt zijn. -/
theorem singletons_add_pair_le {cA cB : H.ConnectedComponent} (hne : cA ≠ cB)
    (hA : cA.supp.ncard ≠ 1) (hB : cB.supp.ncard ≠ 1) :
    {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard + cA.supp.ncard + cB.supp.ncard ≤
      Nat.card β := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum := card_eq_sum_supp H
  let T : Finset H.ConnectedComponent := Finset.univ.filter (fun c => c.supp.ncard = 1)
  have hT : {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard = T.card := by
    have hset : {c : H.ConnectedComponent | c.supp.ncard = 1} = ↑T := by
      ext c
      simp [T]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hset, Set.ncard_coe_finset]
  have h1 : T.card = ∑ c ∈ T, c.supp.ncard :=
    (Finset.card_eq_sum_ones T).trans
      (Finset.sum_congr rfl fun c hc => ((Finset.mem_filter.1 hc).2).symm)
  have h2 : ∑ c ∈ T, c.supp.ncard ≤ ∑ c ∈ Finset.univ \ {cA, cB}, c.supp.ncard := by
    refine Finset.sum_le_sum_of_subset ?_
    intro c hc
    have hc1 : c.supp.ncard = 1 := (Finset.mem_filter.1 hc).2
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    rcases Finset.mem_insert.1 hmem with rfl | hmem
    · exact hA hc1
    · rw [Finset.mem_singleton.1 hmem] at hc1
      exact hB hc1
  have h3 : ∑ c ∈ Finset.univ \ {cA, cB}, c.supp.ncard + ∑ c ∈ ({cA, cB} : Finset _), c.supp.ncard
      = ∑ c : H.ConnectedComponent, c.supp.ncard := Finset.sum_sdiff (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at h3
  rw [hT, hsum]
  omega

/-- Hangen alle niet-geïsoleerde hoekpunten samen, dan zijn er hoogstens `t + 1` oneven componenten. -/
theorem ncard_oddComponents_le_los_add_one
    (hconn : ∀ v w, v ∉ geisoleerd H → w ∉ geisoleerd H → H.Reachable v w) :
    H.oddComponents.ncard ≤ (geisoleerd H).ncard + 1 := by
  have hsub : H.oddComponents ⊆
      H.connectedComponentMk '' geisoleerd H ∪ H.connectedComponentMk '' (geisoleerd H)ᶜ := by
    intro c _
    obtain ⟨v, rfl⟩ := c.exists_rep
    by_cases hv : v ∈ geisoleerd H
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  have hone : (H.connectedComponentMk '' (geisoleerd H)ᶜ).ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ConnectedComponent.sound (hconn v w hv hw)
  calc H.oddComponents.ncard
      ≤ (H.connectedComponentMk '' geisoleerd H ∪ H.connectedComponentMk '' (geisoleerd H)ᶜ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (H.connectedComponentMk '' geisoleerd H).ncard
          + (H.connectedComponentMk '' (geisoleerd H)ᶜ).ncard := Set.ncard_union_le _ _
    _ ≤ (geisoleerd H).ncard + 1 := Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) hone

end Algemeen

section Verwijderd

variable {α : Type*} [Fintype α] (G : SimpleGraph α)

/-- Het aantal hoekpunten dat overblijft na verwijdering van `S`. -/
noncomputable def rest (S : Set α) : ℕ := Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts

/-- Het aantal geïsoleerde hoekpunten van `G - S`. -/
noncomputable def los (S : Set α) : ℕ :=
  (geisoleerd ((⊤ : G.Subgraph).deleteVerts S).coe).ncard

theorem rest_add_ncard (S : Set α) : rest G S + S.ncard = Fintype.card α := by
  unfold rest
  rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
    Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S), Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Pariteit: `o + R ≤ 2k + 1` geeft al de Tutte–Berge-voorwaarde. -/
theorem tb_of_add_le (S : Set α) (k : ℕ) (h : oneven G S + rest G S ≤ 2 * k + 1) :
    oneven G S + Fintype.card α ≤ S.ncard + 2 * k := by
  have hpar := odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts S).coe)
  have hc := rest_add_ncard G S
  unfold oneven rest at *
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard
  · obtain ⟨b, hb⟩ := hpar.1 ho
    obtain ⟨a, ha⟩ := ho
    omega
  · have hr : ¬ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts) := fun h' => ho (hpar.2 h')
    rw [Nat.not_odd_iff_even] at ho hr
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hr
    omega

/-- Blijven er hoogstens `k` hoekpunten over, dan geldt de voorwaarde. -/
theorem tb_of_rest_le (S : Set α) (k : ℕ) (h : rest G S ≤ k) :
    oneven G S + Fintype.card α ≤ S.ncard + 2 * k := by
  apply tb_of_add_le
  have h1 := ncard_oddComponents_le ((⊤ : G.Subgraph).deleteVerts S).coe
  unfold oneven rest at *
  omega

/-- De voorwaarde volgt uit `4R + 2t ≤ 6k + 5`, met `t` het aantal geïsoleerde hoekpunten van `G - S`. -/
theorem tb_of_los (S : Set α) (k : ℕ) (h : 4 * rest G S + 2 * los G S ≤ 6 * k + 5) :
    oneven G S + Fintype.card α ≤ S.ncard + 2 * k := by
  apply tb_of_add_le
  have h1 := three_mul_ncard_oddComponents_le ((⊤ : G.Subgraph).deleteVerts S).coe
  have h2 := ncard_singletons_le ((⊤ : G.Subgraph).deleteVerts S).coe
  unfold oneven rest los at *
  omega

/-- Blijft alles over (`R = 2k ≥ m`), dan is `S` leeg en heeft elk hoekpunt van `G - S` een buur zodra dat in `G`
zo is. -/
theorem exists_adj_rest (S : Set α) (k : ℕ) (hm : Fintype.card α ≤ 2 * k)
    (hU : Fintype.card α = 2 * k → ∀ v : α, ∃ w, G.Adj v w) (hR : rest G S = 2 * k)
    (v : ((⊤ : G.Subgraph).deleteVerts S).verts) :
    ∃ w, ((⊤ : G.Subgraph).deleteVerts S).coe.Adj v w := by
  have hc := rest_add_ncard G S
  have hS0 : S.ncard = 0 := by omega
  have hSe : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).1 hS0
  have hall : ∀ x : α, x ∉ S := by
    intro x
    rw [hSe]
    exact Set.notMem_empty x
  obtain ⟨w, hw⟩ := hU (by omega) v.1
  have hwmem : w ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := by
    rw [Subgraph.deleteVerts_verts]
    exact ⟨Set.mem_univ _, hall w⟩
  refine ⟨⟨w, hwmem⟩, ?_⟩
  change ((⊤ : G.Subgraph).deleteVerts S).Adj v.1 w
  rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
  exact ⟨Set.mem_univ _, hall _, Set.mem_univ _, hall _, hw⟩

/-- Eén niet-triviale component en hoogstens één geïsoleerd hoekpunt: de voorwaarde geldt, behalve als
`m = 2k` en `G` zelf een geïsoleerd hoekpunt heeft. -/
theorem tb_of_een_component (S : Set α) (k : ℕ) (hm : Fintype.card α ≤ 2 * k)
    (hconn : ∀ v w, v ∉ geisoleerd ((⊤ : G.Subgraph).deleteVerts S).coe →
      w ∉ geisoleerd ((⊤ : G.Subgraph).deleteVerts S).coe →
      ((⊤ : G.Subgraph).deleteVerts S).coe.Reachable v w)
    (hlos : los G S ≤ 1)
    (hU : Fintype.card α = 2 * k → ∀ v : α, ∃ w, G.Adj v w) :
    oneven G S + Fintype.card α ≤ S.ncard + 2 * k := by
  apply tb_of_add_le
  have h1 := ncard_oddComponents_le_los_add_one ((⊤ : G.Subgraph).deleteVerts S).coe hconn
  have hc := rest_add_ncard G S
  by_cases hR : rest G S + 1 ≤ 2 * k
  · unfold oneven los at *
    omega
  · have hS0 : S.ncard = 0 := by omega
    have hSe : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).1 hS0
    have hcard : Fintype.card α = 2 * k := by omega
    have hall : ∀ x : α, x ∉ S := by
      intro x
      rw [hSe]
      exact Set.notMem_empty x
    have hiso : geisoleerd ((⊤ : G.Subgraph).deleteVerts S).coe = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := hU hcard v.1
      have hvS : v.1 ∉ S := hall _
      have hwS : w ∉ S := hall _
      have hwmem : w ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := by
        rw [Subgraph.deleteVerts_verts]
        exact ⟨Set.mem_univ _, hwS⟩
      apply hv ⟨w, hwmem⟩
      change ((⊤ : G.Subgraph).deleteVerts S).Adj v.1 w
      rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
      exact ⟨Set.mem_univ _, hvS, Set.mem_univ _, hwS, hw⟩
    have hl0 : los G S = 0 := by
      unfold los
      rw [hiso, Set.ncard_empty]
    unfold oneven los at *
    omega

end Verwijderd

end TutteLean

