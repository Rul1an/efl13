module
public import EFL13.BoundedStelsel
public import EFL13.Crossing
@[expose] public section

/-!
# Twee of meer niet-triviale componenten

Het resterende deel van de gevalsanalyse: als twee niet-geïsoleerde lijnen in verschillende componenten liggen,
geldt `o + R ≤ 2k + 1` voor `r ≥ 4` en `k ≥ r(r-1) + 1`. De twee kruistellingen komen uit `Crossing.lean`
(Codex, onveranderde kopie).
-/

namespace TutteLean

open SimpleGraph

section
variable {β : Type*} {H : SimpleGraph β}

/-- Een niet-geïsoleerd hoekpunt heeft een buur. -/
theorem exists_adj_of_not_los {v : β} (hv : v ∉ geisoleerd H) : ∃ w, H.Adj v w := by
  by_contra h
  exact hv (fun w hw => h ⟨w, hw⟩)

end

variable {β : Type*} [Fintype β] {V : Type*} [DecidableEq V]

namespace Stelsel

variable {H : SimpleGraph β} {ℓ : β → Finset V} {r k : ℕ} (st : Stelsel H ℓ r k)
include st

theorem linearOn_image (P : Finset β) : EFLResearch.LinearOn (P.image ℓ) := by
  intro a ha b hb hab x y hxa hxb hya hyb
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hb
  exact st.lin u u' (fun e => hab (by rw [e])) x y hxa hxb hya hyb

theorem rang_image (P : Finset β) : ∀ b ∈ P.image ℓ, b.card ≤ r := by
  intro b hb
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hb
  exact st.rang u

/-- Een niet-triviale component heeft geen gemeenschappelijk punt. -/
theorem geen_pool {v : β} (hv : v ∉ geisoleerd H) (P : Finset β)
    (hP : ∀ u, H.connectedComponentMk u = H.connectedComponentMk v → u ∈ P) (x : V) :
    ∃ a ∈ P.image ℓ, x ∉ a := by
  obtain ⟨w, hw⟩ := exists_adj_of_not_los hv
  have hd : Disjoint (ℓ v) (ℓ w) := ((st.adj v w).1 hw).2
  by_cases hx : x ∈ ℓ v
  · exact ⟨ℓ w, Finset.mem_image.2
      ⟨w, hP w (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm, rfl⟩,
      fun hxw => Finset.disjoint_left.1 hd hx hxw⟩
  · exact ⟨ℓ v, Finset.mem_image.2 ⟨v, hP v rfl, rfl⟩, hx⟩

/-- Buiten een niet-triviale component liggen hoogstens `r²` lijnen. -/
theorem buiten_le_kwadraat {v w : β} (hvw : H.Adj v w)
    [DecidablePred fun u => H.connectedComponentMk u = H.connectedComponentMk v] :
    (Finset.univ.filter fun u => ¬ H.connectedComponentMk u = H.connectedComponentMk v).card
      ≤ r * r := by
  have hd : Disjoint (ℓ v) (ℓ w) := ((st.adj v w).1 hvw).2
  refine (st.card_le_disjunct (ℓ v) (ℓ w) hd _ ?_).trans
    (Nat.mul_le_mul (st.rang v) (st.rang w))
  intro u hu
  have hne : ¬ H.connectedComponentMk u = H.connectedComponentMk v := (Finset.mem_filter.1 hu).2
  have h1 : ¬ H.Reachable u v := fun h => hne (ConnectedComponent.eq.2 h)
  have h2 : ¬ H.Reachable u w := fun h => h1 (h.trans hvw.reachable.symm)
  obtain ⟨y, hy1, hy2⟩ := st.snijdt_of_not_reachable h1
  obtain ⟨z, hz1, hz2⟩ := st.snijdt_of_not_reachable h2
  exact ⟨⟨y, hy2, hy1⟩, ⟨z, hz2, hz1⟩⟩

/-- Buiten een niet-triviale component met meer dan `r` lijnen liggen hoogstens `r + (r-1)²` lijnen
(de kruistelling). -/
theorem buiten_le_kruising {v : β} (hv : v ∉ geisoleerd H)
    [DecidablePred fun u => H.connectedComponentMk u = H.connectedComponentMk v]
    (hmany : r <
      (Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk v).card) :
    (Finset.univ.filter fun u => ¬ H.connectedComponentMk u = H.connectedComponentMk v).card
      ≤ r + (r - 1) * (r - 1) := by
  classical
  have hdis := Finset.disjoint_filter_filter_not (Finset.univ : Finset β) Finset.univ
    (fun u => H.connectedComponentMk u = H.connectedComponentMk v)
  have h := EFLResearch.crossing_rank_bound
    ((Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk v).image ℓ)
    ((Finset.univ.filter fun u => ¬ H.connectedComponentMk u = H.connectedComponentMk v).image ℓ)
    r ((Finset.disjoint_image st.inj).2 hdis)
    (by rw [← Finset.image_union]; exact st.linearOn_image _)
    (by rw [← Finset.image_union]; exact st.rang_image _)
    (by rw [Finset.card_image_of_injective _ st.inj]; exact hmany)
    (st.geen_pool hv _ (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
    (by
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hb
      have h1 : H.connectedComponentMk u = H.connectedComponentMk v := (Finset.mem_filter.1 hu).2
      have h2 : ¬ H.connectedComponentMk u' = H.connectedComponentMk v :=
        (Finset.mem_filter.1 hu').2
      have h3 : ¬ H.Reachable u u' := fun h => h2 ((ConnectedComponent.eq.2 h).symm.trans h1)
      obtain ⟨x, hx1, hx2⟩ := st.snijdt_of_not_reachable h3
      exact ⟨x, hx1, hx2⟩)
  rwa [Finset.card_image_of_injective _ st.inj] at h

/-- Twee niet-triviale componenten kunnen niet allebei precies `r(r-1) + 1` lijnen hebben. -/
theorem geen_twee_uitersten (h2 : 2 ≤ r) {v w : β} (hv : v ∉ geisoleerd H)
    (hw : w ∉ geisoleerd H) (hvw : ¬ H.Reachable v w)
    [DecidablePred fun u => H.connectedComponentMk u = H.connectedComponentMk v]
    [DecidablePred fun u => H.connectedComponentMk u = H.connectedComponentMk w]
    (ha : (Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk v).card
      = r * (r - 1) + 1)
    (hb : (Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk w).card
      = r * (r - 1) + 1) : False := by
  classical
  have e : r - 1 + 1 = r := by omega
  have hdis : Disjoint
      (Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk v)
      (Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk w) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hvw (ConnectedComponent.eq.1
      (((Finset.mem_filter.1 hu).2).symm.trans (Finset.mem_filter.1 hu').2))
  exact EFLResearch.no_equal_crossing_extremes
    ((Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk v).image ℓ)
    ((Finset.univ.filter fun u => H.connectedComponentMk u = H.connectedComponentMk w).image ℓ)
    (r - 1) (by omega) ((Finset.disjoint_image st.inj).2 hdis)
    (by rw [← Finset.image_union]; exact st.linearOn_image _)
    (by rw [e, ← Finset.image_union]; exact st.rang_image _)
    (by rw [e, Finset.card_image_of_injective _ st.inj]; exact ha)
    (by rw [e, Finset.card_image_of_injective _ st.inj]; exact hb)
    (st.geen_pool hv _ (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
    (st.geen_pool hw _ (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
    (by
      intro a ha' b hb'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hb'
      have h1 : H.connectedComponentMk u = H.connectedComponentMk v := (Finset.mem_filter.1 hu).2
      have h2' : H.connectedComponentMk u' = H.connectedComponentMk w :=
        (Finset.mem_filter.1 hu').2
      have h3 : ¬ H.Reachable u u' := fun h =>
        hvw (ConnectedComponent.eq.1 (h1.symm.trans ((ConnectedComponent.eq.2 h).trans h2')))
      obtain ⟨x, hx1, hx2⟩ := st.snijdt_of_not_reachable h3
      exact ⟨x, hx1, hx2⟩)

/-- Twee geïsoleerde lijnen: hoogstens `r + (r-1)²` of hoogstens `k + (r-1)²` lijnen. -/
theorem card_le_of_twee_los (h2 : 2 ≤ (geisoleerd H).ncard) :
    Fintype.card β ≤ r + (r - 1) * (r - 1) ∨ Fintype.card β ≤ k + (r - 1) * (r - 1) := by
  obtain h | ⟨x, -, hoff⟩ := st.los_structuur h2
  · exact Or.inl h
  · right
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun w => x ∈ ℓ w)
    rw [Finset.card_univ] at hsplit
    have hon := st.graad x
    omega

/-- Bij twee niet-triviale componenten en meer dan `r + (r-1)²` lijnen zijn er hoogstens `r - 1` geïsoleerde
lijnen. -/
theorem los_lt (h2 : 2 ≤ r) (hR : r + (r - 1) * (r - 1) < Fintype.card β) {v w : β}
    (hv : v ∉ geisoleerd H) (hw : w ∉ geisoleerd H) (hvw : ¬ H.Reachable v w) :
    (geisoleerd H).ncard + 1 ≤ r := by
  classical
  by_contra hcon
  have ht2 : 2 ≤ (geisoleerd H).ncard := by omega
  obtain h | ⟨x, hx, hoff⟩ := st.los_structuur ht2
  · omega
  obtain ⟨v', hv'⟩ := exists_adj_of_not_los hv
  have hd : Disjoint (ℓ v) (ℓ v') := ((st.adj v v').1 hv').2
  obtain ⟨u₀, hu₀⟩ : ∃ u, x ∉ ℓ u := by
    by_cases hxv : x ∈ ℓ v
    · exact ⟨v', fun h => Finset.disjoint_left.1 hd hxv h⟩
    · exact ⟨v, hxv⟩
  have htr := st.los_le hx hu₀
  have hLcard : (Finset.univ.filter (· ∈ geisoleerd H)).card = r := by
    rw [← ncard_los_eq H]
    omega
  -- elk punt van een lijn buiten `x` ligt op een geïsoleerde lijn
  have hpunt : ∀ u, x ∉ ℓ u → ∀ p ∈ ℓ u, ∃ i ∈ geisoleerd H, p ∈ ℓ i := by
    intro u hu p hp
    let f : β → V := fun i => if h : ∃ y ∈ ℓ u, y ∈ ℓ i then h.choose else x
    have hf : ∀ i ∈ Finset.univ.filter (· ∈ geisoleerd H), f i ∈ ℓ u ∧ f i ∈ ℓ i := by
      intro i hi
      have hi' : i ∈ geisoleerd H := (Finset.mem_filter.1 hi).2
      have n : i ≠ u := fun e => hu (e ▸ hx i hi')
      obtain ⟨y, hy1, hy2⟩ := st.snijdt_of_los hi' n
      have h : ∃ y ∈ ℓ u, y ∈ ℓ i := ⟨y, hy2, hy1⟩
      simp only [f, dite_eq_left h]
      exact h.choose_spec
    have hinj : Set.InjOn f ↑(Finset.univ.filter (· ∈ geisoleerd H)) := by
      intro i hi j hj e
      by_contra hne
      have hi' : i ∈ geisoleerd H := (Finset.mem_filter.1 hi).2
      have hj' : j ∈ geisoleerd H := (Finset.mem_filter.1 hj).2
      have hxy := st.lin i j hne x (f i) (hx i hi') (hx j hj') (hf i hi).2 (e ▸ (hf j hj).2)
      exact hu (hxy ▸ (hf i hi).1)
    have himg : (Finset.univ.filter (· ∈ geisoleerd H)).image f = ℓ u := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
        exact (hf i hi).1
      · rw [Finset.card_image_of_injOn hinj, hLcard]
        exact st.rang u
    rw [← himg] at hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨i, (Finset.mem_filter.1 hi).2, (hf i hi).2⟩
  -- een niet-geïsoleerde lijn door `x` is disjunct van elke lijn buiten `x`
  have hadj : ∀ y, y ∉ geisoleerd H → x ∈ ℓ y → ∀ u, x ∉ ℓ u → H.Adj y u := by
    intro y hy hxy u hu
    rw [st.adj]
    refine ⟨fun e => hu (e ▸ hxy), Finset.disjoint_left.2 ?_⟩
    intro p hpy hpu
    obtain ⟨i, hi, hpi⟩ := hpunt u hu p hpu
    have n : i ≠ y := fun e => hy (e ▸ hi)
    have hxp := st.lin i y n x p (hx i hi) hxy hpi hpy
    exact hu (hxp ▸ hpu)
  -- er is zo'n lijn
  obtain ⟨y₀, hy₀, hxy₀⟩ : ∃ y, y ∉ geisoleerd H ∧ x ∈ ℓ y := by
    by_contra hnone
    have hsub : Finset.univ.filter (fun z => x ∈ ℓ z) ⊆ Finset.univ.filter (· ∈ geisoleerd H) := by
      intro y hy
      have hxy : x ∈ ℓ y := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hyl
      exact hnone ⟨y, hyl, hxy⟩
    have hc := Finset.card_le_card hsub
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun z => x ∈ ℓ z)
    rw [Finset.card_univ] at hsplit
    omega
  have hreach : ∀ z, z ∉ geisoleerd H → H.Reachable y₀ z := by
    intro z hz
    by_cases hxz : x ∈ ℓ z
    · exact (hadj y₀ hy₀ hxy₀ u₀ hu₀).reachable.trans (hadj z hz hxz u₀ hu₀).reachable.symm
    · exact (hadj y₀ hy₀ hxy₀ z hxz).reachable
  exact hvw ((hreach v hv).symm.trans (hreach w hw))

/-- **Twee niet-triviale componenten.** Dan geldt `o + R ≤ 2k + 1` zonder uitzondering. -/
theorem meer_componenten (hr : 4 ≤ r) (hQ : r * (r - 1) + 1 ≤ k) {v w : β}
    (hv : v ∉ geisoleerd H) (hw : w ∉ geisoleerd H) (hvw : ¬ H.Reachable v w) :
    H.oddComponents.ncard + Fintype.card β ≤ 2 * k + 1 := by
  classical
  have hq := kwadraat_le hQ
  have hqe : r + (r - 1) * (r - 1) = r * (r - 1) + 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have ho := ncard_oddComponents_le H
  rw [Nat.card_eq_fintype_card] at ho
  by_cases hRk : Fintype.card β ≤ k
  · omega
  have ht := st.los_lt (by omega) (by omega) hv hw hvw
  have hts := ncard_singletons_le H
  have h3 := three_mul_ncard_oddComponents_le H
  rw [Nat.card_eq_fintype_card] at h3
  have hne : H.connectedComponentMk v ≠ H.connectedComponentMk w :=
    fun e => hvw (ConnectedComponent.eq.1 e)
  by_cases hbig : r < (H.connectedComponentMk v).supp.ncard ∧
      r < (H.connectedComponentMk w).supp.ncard
  · obtain ⟨hbA, hbB⟩ := hbig
    have hA := card_filter_mk H (H.connectedComponentMk v)
    have hB := card_filter_mk H (H.connectedComponentMk w)
    have hsA := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun u => H.connectedComponentMk u = H.connectedComponentMk v)
    have hsB := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun u => H.connectedComponentMk u = H.connectedComponentMk w)
    rw [Finset.card_univ] at hsA hsB
    have kA := st.buiten_le_kruising hv (by rw [hA]; exact hbA)
    have kB := st.buiten_le_kruising hw (by rw [hB]; exact hbB)
    have p1 := three_mul_odd_add_pair_le H hne
    have p0 := singletons_add_pair_le H hne (by omega) (by omega)
    rw [Nat.card_eq_fintype_card] at p1 p0
    by_contra hcon
    have oddA : Odd (H.connectedComponentMk v).supp.ncard := by
      by_contra h
      have p2 := three_mul_odd_add_pair_le_of_even H hne h
      rw [Nat.card_eq_fintype_card] at p2
      omega
    by_cases t0 : {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard = 0
    · exact st.geen_twee_uitersten (by omega) hv hw hvw (by rw [hA]; omega) (by rw [hB]; omega)
    by_cases t1 : {c : H.ConnectedComponent | c.supp.ncard = 1}.ncard = 1
    · have ha : (H.connectedComponentMk v).supp.ncard = r * (r - 1) := by omega
      rw [ha] at oddA
      exact (Nat.not_odd_iff_even.2 (Nat.even_mul_pred_self r)) oddA
    · obtain h | h := st.card_le_of_twee_los (by omega) <;> omega
  · obtain ⟨u, hu, hsmall⟩ :
        ∃ u, u ∉ geisoleerd H ∧ (H.connectedComponentMk u).supp.ncard ≤ r := by
      by_cases h : r < (H.connectedComponentMk v).supp.ncard
      · exact ⟨w, hw, Nat.le_of_not_lt (fun h' => hbig ⟨h, h'⟩)⟩
      · exact ⟨v, hv, Nat.le_of_not_lt h⟩
    obtain ⟨u', hu'⟩ := exists_adj_of_not_los hu
    have kO := st.buiten_le_kwadraat hu'
    have hC := card_filter_mk H (H.connectedComponentMk u)
    have hsC := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun z => H.connectedComponentMk z = H.connectedComponentMk u)
    rw [Finset.card_univ] at hsC
    have s1 := three_mul_odd_add_even_le H (H.connectedComponentMk u)
    rw [Nat.card_eq_fintype_card] at s1
    rcases Nat.lt_or_ge r 5 with h5 | h5
    · have h4 : r = 4 := by omega
      subst h4
      by_cases hodd : Odd (H.connectedComponentMk u).supp.ncard
      · rw [Nat.odd_iff] at hodd
        omega
      · have s2 := s1 hodd
        omega
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 5 := ⟨r - 5, by omega⟩
      have e1 : (s + 5) * (s + 5) = s * s + 10 * s + 25 := by ring
      have e2 : (s + 5) * (s + 5 - 1) = s * s + 9 * s + 20 := by
        have e3 : s + 5 - 1 = s + 4 := by omega
        rw [e3]
        ring
      omega

/-- **De Tutte–Berge-voorwaarde voor een lijnstelsel.** Voor `r ≥ 4`, `k ≥ r(r-1) + 1` en `R ≤ 2k` geldt
`o + R ≤ 2k + 1`, behalve als `R = 2k` en er een lijn is die alle andere snijdt. -/
theorem oneven_add_card_le (hr : 4 ≤ r) (hQ : r * (r - 1) + 1 ≤ k) (hm : Fintype.card β ≤ 2 * k)
    (hU : Fintype.card β = 2 * k → ∀ v : β, ∃ w, H.Adj v w) :
    H.oddComponents.ncard + Fintype.card β ≤ 2 * k + 1 := by
  by_cases hconn : ∀ v w, v ∉ geisoleerd H → w ∉ geisoleerd H → H.Reachable v w
  · exact st.een_component hQ hm hconn hU
  · obtain ⟨v, w, hv, hw, hvw⟩ :
        ∃ v w, v ∉ geisoleerd H ∧ w ∉ geisoleerd H ∧ ¬ H.Reachable v w := by
      by_contra h
      apply hconn
      intro v w hv hw
      by_contra hvw
      exact h ⟨v, w, hv, hw, hvw⟩
    exact st.meer_componenten hr hQ hv hw hvw

end Stelsel

end TutteLean

