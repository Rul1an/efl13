module
import Mathlib.Tactic.Ring
public import EFL13.BoundedComponenten
public import Mathlib.Data.Finset.Prod
@[expose] public section

/-!
# Lijnstelsels: een eindige graaf waarvan de hoekpunten lijnen zijn en de kanten disjuncte paren

De meetkunde van het koppelingslemma, los van de vraag welke lijnen zijn verwijderd. `Stelsel H ℓ r k` zegt dat
`ℓ` de hoekpunten van `H` injectief op lijnen van hoogstens `r` punten afbeeldt, dat twee lijnen hoogstens één punt
delen, dat door elk punt hoogstens `k` lijnen gaan, en dat `H` de disjunctiegraaf is.
-/

namespace TutteLean

open SimpleGraph

variable {β : Type*} [Fintype β] {V : Type*} [DecidableEq V]

/-- Een lineair lijnstelsel van rang `r` en graad `k` met zijn disjunctiegraaf. -/
structure Stelsel (H : SimpleGraph β) (ℓ : β → Finset V) (r k : ℕ) : Prop where
  inj : Function.Injective ℓ
  adj : ∀ v w, H.Adj v w ↔ v ≠ w ∧ Disjoint (ℓ v) (ℓ w)
  lin : ∀ v w, v ≠ w → ∀ x y, x ∈ ℓ v → x ∈ ℓ w → y ∈ ℓ v → y ∈ ℓ w → x = y
  rang : ∀ v, (ℓ v).card ≤ r
  graad : ∀ x, (Finset.univ.filter (fun v => x ∈ ℓ v)).card ≤ k

/-- `r + (r-1)² ≤ k` volgt uit `r(r-1) + 1 ≤ k`. -/
theorem kwadraat_le {r k : ℕ} (hQ : r * (r - 1) + 1 ≤ k) : r + (r - 1) * (r - 1) ≤ k := by
  rcases r with _ | s
  · simp
  · have e : (s + 1) * (s + 1 - 1) + 1 = s + 1 + (s + 1 - 1) * (s + 1 - 1) := by
      simp only [Nat.add_sub_cancel]
      ring
    omega

/-- De geïsoleerde hoekpunten als eindige verzameling. -/
theorem ncard_los_eq (H : SimpleGraph β) [DecidablePred (· ∈ geisoleerd H)] :
    (geisoleerd H).ncard = (Finset.univ.filter (· ∈ geisoleerd H)).card := by
  have hset : geisoleerd H = ↑(Finset.univ.filter (· ∈ geisoleerd H)) := by
    ext v
    simp
  conv_lhs => rw [hset]
  exact Set.ncard_coe_finset _

namespace Stelsel

variable {H : SimpleGraph β} {ℓ : β → Finset V} {r k : ℕ} (st : Stelsel H ℓ r k)
include st

theorem snijdt_of_not_adj {v w : β} (hne : v ≠ w) (h : ¬ H.Adj v w) :
    ∃ x, x ∈ ℓ v ∧ x ∈ ℓ w := by
  rw [st.adj] at h
  exact Finset.not_disjoint_iff.1 (fun hd => h ⟨hne, hd⟩)

/-- Een geïsoleerde lijn snijdt elke andere lijn. -/
theorem snijdt_of_los {v w : β} (hv : v ∈ geisoleerd H) (hne : v ≠ w) :
    ∃ x, x ∈ ℓ v ∧ x ∈ ℓ w :=
  st.snijdt_of_not_adj hne (hv w)

/-- Lijnen uit verschillende componenten snijden. -/
theorem snijdt_of_not_reachable {v w : β} (h : ¬ H.Reachable v w) :
    ∃ x, x ∈ ℓ v ∧ x ∈ ℓ w := by
  refine st.snijdt_of_not_adj ?_ (fun ha => h ha.reachable)
  intro e
  subst e
  exact h (Reachable.refl _)

/-- Lijnen door een punt `x` die allemaal een lijn `a` buiten `x` snijden: hoogstens `|a|`. -/
theorem card_le_of_dwars (S : Finset β) (a : Finset V) (x : V) (hx : x ∉ a)
    (hS : ∀ v ∈ S, x ∈ ℓ v ∧ ∃ y ∈ a, y ∈ ℓ v) : S.card ≤ a.card := by
  classical
  let f : β → V := fun v => if h : ∃ y ∈ a, y ∈ ℓ v then h.choose else x
  have hf : ∀ v ∈ S, f v ∈ a ∧ f v ∈ ℓ v := by
    intro v hv
    have h := (hS v hv).2
    simp only [f, dite_eq_left h]
    exact h.choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    exact (hf v hv).1
  · intro v hv w hw e
    by_contra hne
    have h1 := hf v hv
    have h2 := hf w hw
    have hxy := st.lin v w hne x (f v) (hS v hv).1 (hS w hw).1 h1.2 (e ▸ h2.2)
    exact hx (hxy ▸ h1.1)

/-- Lijnen buiten `x` die twee lijnen door `x` snijden: hoogstens `(r-1)²`. -/
theorem card_le_rooster {v₁ v₂ : β} (hne : v₁ ≠ v₂) {x : V} (h₁ : x ∈ ℓ v₁) (h₂ : x ∈ ℓ v₂)
    (S : Finset β)
    (hS : ∀ w ∈ S, x ∉ ℓ w ∧ (∃ y ∈ ℓ v₁, y ∈ ℓ w) ∧ ∃ y ∈ ℓ v₂, y ∈ ℓ w) :
    S.card ≤ (r - 1) * (r - 1) := by
  classical
  let pick : Finset V → β → V := fun u w => if h : ∃ y ∈ u, y ∈ ℓ w then h.choose else x
  have hp : ∀ (u : Finset V) (w : β), (∃ y ∈ u, y ∈ ℓ w) → pick u w ∈ u ∧ pick u w ∈ ℓ w := by
    intro u w h
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  have hcard : S.card ≤ (((ℓ v₁).erase x) ×ˢ ((ℓ v₂).erase x)).card := by
    apply Finset.card_le_card_of_injOn (fun w => (pick (ℓ v₁) w, pick (ℓ v₂) w))
    · intro w hw
      obtain ⟨hxw, m1, m2⟩ := hS w hw
      obtain ⟨p1, p2⟩ := hp _ w m1
      obtain ⟨q1, q2⟩ := hp _ w m2
      apply Finset.mem_product.2
      exact ⟨Finset.mem_erase.2 ⟨fun e => hxw (e ▸ p2), p1⟩,
        Finset.mem_erase.2 ⟨fun e => hxw (e ▸ q2), q1⟩⟩
    · intro w hw w' hw' e
      by_contra hww
      obtain ⟨hxw, m1, m2⟩ := hS w hw
      obtain ⟨-, m1', m2'⟩ := hS w' hw'
      obtain ⟨p1, p2⟩ := hp _ w m1
      obtain ⟨q1, q2⟩ := hp _ w m2
      have e1 : pick (ℓ v₁) w = pick (ℓ v₁) w' := congrArg Prod.fst e
      have e2 : pick (ℓ v₂) w = pick (ℓ v₂) w' := congrArg Prod.snd e
      have same := st.lin w w' hww _ _ p2 (e1 ▸ (hp _ w' m1').2) q2 (e2 ▸ (hp _ w' m2').2)
      have px := st.lin v₁ v₂ hne _ _ p1 (same ▸ q1) h₁ h₂
      exact hxw (px ▸ p2)
  rw [Finset.card_product, Finset.card_erase_of_mem h₁, Finset.card_erase_of_mem h₂] at hcard
  exact hcard.trans (Nat.mul_le_mul (Nat.sub_le_sub_right (st.rang v₁) 1)
    (Nat.sub_le_sub_right (st.rang v₂) 1))

/-- Lijnen die twee disjuncte puntverzamelingen `a` en `c` snijden: hoogstens `|a|·|c|`. -/
theorem card_le_disjunct (a c : Finset V) (hac : Disjoint a c) (S : Finset β)
    (hS : ∀ w ∈ S, (∃ y ∈ a, y ∈ ℓ w) ∧ ∃ y ∈ c, y ∈ ℓ w) : S.card ≤ a.card * c.card := by
  classical
  obtain hV | ⟨⟨x⟩⟩ := isEmpty_or_nonempty V
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨y, -, -⟩ := (hS w hw).1
      exact hV.elim y
    rw [hS0, Finset.card_empty]
    exact Nat.zero_le _
  let pick : Finset V → β → V := fun u w => if h : ∃ y ∈ u, y ∈ ℓ w then h.choose else x
  have hp : ∀ (u : Finset V) (w : β), (∃ y ∈ u, y ∈ ℓ w) → pick u w ∈ u ∧ pick u w ∈ ℓ w := by
    intro u w h
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun w => (pick a w, pick c w))
  · intro w hw
    obtain ⟨m1, m2⟩ := hS w hw
    apply Finset.mem_product.2
    exact ⟨(hp _ w m1).1, (hp _ w m2).1⟩
  · intro w hw w' hw' e
    by_contra hww
    obtain ⟨m1, m2⟩ := hS w hw
    obtain ⟨m1', m2'⟩ := hS w' hw'
    obtain ⟨p1, p2⟩ := hp _ w m1
    obtain ⟨q1, q2⟩ := hp _ w m2
    have e1 : pick a w = pick a w' := congrArg Prod.fst e
    have e2 : pick c w = pick c w' := congrArg Prod.snd e
    have same := st.lin w w' hww _ _ p2 (e1 ▸ (hp _ w' m1').2) q2 (e2 ▸ (hp _ w' m2').2)
    exact Finset.disjoint_left.1 hac p1 (same ▸ q1)

/-- Twee geïsoleerde lijnen: hoogstens `r + (r-1)²` lijnen, of alle geïsoleerde lijnen gaan door één punt `x`
waarbuiten hoogstens `(r-1)²` lijnen liggen. -/
theorem los_structuur (h2 : 2 ≤ (geisoleerd H).ncard) :
    Fintype.card β ≤ r + (r - 1) * (r - 1) ∨
      ∃ x, (∀ v ∈ geisoleerd H, x ∈ ℓ v) ∧
        (Finset.univ.filter (fun w => x ∉ ℓ w)).card ≤ (r - 1) * (r - 1) := by
  classical
  obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h2
  obtain ⟨x, hx₁, hx₂⟩ := st.snijdt_of_los hv₁ hne
  have hoff : (Finset.univ.filter (fun w => x ∉ ℓ w)).card ≤ (r - 1) * (r - 1) := by
    apply st.card_le_rooster hne hx₁ hx₂
    intro w hw
    have hxw : x ∉ ℓ w := (Finset.mem_filter.1 hw).2
    have n1 : v₁ ≠ w := fun e => hxw (e ▸ hx₁)
    have n2 : v₂ ≠ w := fun e => hxw (e ▸ hx₂)
    obtain ⟨y, hy1, hy2⟩ := st.snijdt_of_los hv₁ n1
    obtain ⟨z, hz1, hz2⟩ := st.snijdt_of_los hv₂ n2
    exact ⟨hxw, ⟨y, hy1, hy2⟩, ⟨z, hz1, hz2⟩⟩
  by_cases hall : ∀ v ∈ geisoleerd H, x ∈ ℓ v
  · exact Or.inr ⟨x, hall, hoff⟩
  · left
    obtain ⟨u, hu⟩ := not_forall.1 hall
    obtain ⟨hu, hxu⟩ := Classical.not_imp.1 hu
    have hon : (Finset.univ.filter (fun w => x ∈ ℓ w)).card ≤ (ℓ u).card := by
      apply st.card_le_of_dwars _ _ x hxu
      intro w hw
      have hxw : x ∈ ℓ w := (Finset.mem_filter.1 hw).2
      have n : u ≠ w := fun e => hxu (e ▸ hxw)
      obtain ⟨y, hy1, hy2⟩ := st.snijdt_of_los hu n
      exact ⟨hxw, y, hy1, hy2⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      (fun w => x ∈ ℓ w)
    rw [Finset.card_univ] at hsplit
    have hru := st.rang u
    omega

/-- Gaan alle geïsoleerde lijnen door `x` en mist een lijn `x`, dan zijn er hoogstens `r` geïsoleerde lijnen. -/
theorem los_le {x : V} (hx : ∀ v ∈ geisoleerd H, x ∈ ℓ v) {u : β} (hu : x ∉ ℓ u) :
    (geisoleerd H).ncard ≤ r := by
  classical
  rw [ncard_los_eq H]
  refine (st.card_le_of_dwars _ (ℓ u) x hu ?_).trans (st.rang u)
  intro v hv
  have hv' : v ∈ geisoleerd H := (Finset.mem_filter.1 hv).2
  have n : v ≠ u := fun e => hu (e ▸ hx v hv')
  obtain ⟨y, hy1, hy2⟩ := st.snijdt_of_los hv' n
  exact ⟨hx v hv', y, hy2, hy1⟩

/-- **Hoogstens één niet-triviale component.** Dan geldt `o + R ≤ 2k + 1`, behalve als `R = 2k` en er een lijn is
die alle andere snijdt. -/
theorem een_component (hQ : r * (r - 1) + 1 ≤ k) (hm : Fintype.card β ≤ 2 * k)
    (hconn : ∀ v w, v ∉ geisoleerd H → w ∉ geisoleerd H → H.Reachable v w)
    (hU : Fintype.card β = 2 * k → ∀ v : β, ∃ w, H.Adj v w) :
    H.oddComponents.ncard + Fintype.card β ≤ 2 * k + 1 := by
  classical
  have ho1 := ncard_oddComponents_le_los_add_one H hconn
  have ho2 := ncard_oddComponents_le H
  rw [Nat.card_eq_fintype_card] at ho2
  have hq := kwadraat_le hQ
  by_cases ht : (geisoleerd H).ncard ≤ 1
  · by_cases hR : Fintype.card β + 1 ≤ 2 * k
    · omega
    · have hiso : geisoleerd H = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨w, hw⟩ := hU (by omega) v
        exact hv w hw
      rw [hiso, Set.ncard_empty] at ho1
      omega
  · obtain h | ⟨x, hx, hoff⟩ := st.los_structuur (by omega)
    · omega
    · have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
        (fun w => x ∈ ℓ w)
      rw [Finset.card_univ] at hsplit
      have hon := st.graad x
      by_cases hu : ∃ u, x ∉ ℓ u
      · obtain ⟨u, hu⟩ := hu
        have ht' := st.los_le hx hu
        omega
      · have hnone : (Finset.univ.filter (fun w => x ∉ ℓ w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hw
          exact hu ⟨w, hw⟩
        omega

end Stelsel

end TutteLean

