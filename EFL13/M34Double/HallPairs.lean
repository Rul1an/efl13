module
public import EFL13.M32.HubColor
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFL13M34Double
open Finset EFL13Geometry EFLThreeFivesM25 TutteLean

variable {T : Family}

def used (c : T → Fin 13) (x : Fin 13) : Finset (Fin 13) :=
  (univ.filter (fun L : T => x ∈ L.val)).image c

theorem used_iff (c : T → Fin 13) (x : Fin 13) (v : Fin 13) :
    v ∈ used c x ↔ ∃ L : T, x ∈ L.val ∧ c L = v := by
  simp [used]

theorem used_card (c : T → Fin 13)
    (proper : ∀ a b, a ≠ b → c a = c b → (disj T).Adj a b) (x : Fin 13) :
    (used c x).card = deg T x := by
  unfold used
  rw [card_image_of_injOn]
  · classical
    change (univ.filter (fun L : T => x ∈ L.val)).card = (T.filter (x ∈ ·)).card
    exact card_bij' (fun L _ => L.val) (fun L h => (⟨L,(mem_filter.mp h).1⟩ : T))
      (fun L hl => mem_filter.mpr ⟨L.property,(mem_filter.mp hl).2⟩)
      (fun L hl => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha b hb eq
    by_contra ne
    exact disjoint_left.mp (proper a b ne eq).2 (mem_filter.mp ha).2 (mem_filter.mp hb).2

def internal (c : T → Fin 13) (S : Line) (v : Fin 13) : Family :=
  (S.powersetCard 2).filter (fun L => ∃ M : T, c M = v ∧ L ⊆ M.val)

private theorem num_cost {a b k : ℕ} (a3 : a ≤ 3) (b3 : b ≤ 3)
    (k3 : 3 ≤ k) (k6 : k ≤ 6) (hit : k ≤ a + b) :
    (if k = 3 then 1 else if k = 4 then 2 else if k = 5 then 4 else 6) ≤
      a.choose 2 + b.choose 2 := by
  interval_cases a <;> interval_cases b <;> interval_cases k <;> decide

theorem cost_internal (c : T → Fin 13) (tri : ∀ L ∈ T, L.card = 3)
    (proper : ∀ a b, a ≠ b → c a = c b → (disj T).Adj a b)
    (few : ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e)
    {S : Line} {v : Fin 13} {k : ℕ} (k3 : 3 ≤ k) (k6 : k ≤ 6)
    (hit : k ≤ (S.filter (fun x => v ∈ used c x)).card) :
    (if k = 3 then 1 else if k = 4 then 2 else if k = 5 then 4 else 6) ≤ (internal c S v).card := by
  classical
  let R := (univ : Finset T).filter (fun L => c L = v)
  have size : R.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ar⟩ := card_pos.mp (show 0 < R.card by omega)
    have card := card_erase_of_mem ar
    obtain ⟨b,br,e,er,be⟩ := one_lt_card.mp (show 1 < (R.erase a).card by omega)
    have ha := (mem_filter.mp ar).2
    have hb := (mem_filter.mp (mem_erase.mp br).2).2
    have he := (mem_filter.mp (mem_erase.mp er).2).2
    rcases few a b e (ha.trans hb.symm) (ha.trans he.symm) with h | h | h
    · exact (mem_erase.mp br).1 h.symm
    · exact (mem_erase.mp er).1 h.symm
    · exact be h
  have covers (x : Fin 13) (hx : x ∈ S.filter (fun x => v ∈ used c x)) :
      ∃ L ∈ R, x ∈ S ∩ L.val := by
    obtain ⟨L,xl,cl⟩ := (used_iff c x v).mp (mem_filter.mp hx).2
    exact ⟨L,mem_filter.mpr ⟨mem_univ _,cl⟩,mem_inter.mpr ⟨(mem_filter.mp hx).1,xl⟩⟩
  have each (L : T) : (S ∩ L.val).card ≤ 3 :=
    (card_le_card inter_subset_right).trans (tri L.val L.property).le
  have pin (L : T) (lr : L ∈ R) : (S ∩ L.val).powersetCard 2 ⊆ internal c S v := by
    intro P hp
    obtain ⟨sub,pc⟩ := mem_powersetCard.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans inter_subset_left,pc⟩,
      ⟨L,(mem_filter.mp lr).2,sub.trans inter_subset_right⟩⟩
  by_cases small : R.card ≤ 1
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (fun x => v ∈ used c x)).card by omega)
    obtain ⟨L,lr,_⟩ := covers x hx
    have one : R = {L} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr lr) (by simp; omega)).symm
    have sub : S.filter (fun x => v ∈ used c x) ⊆ S ∩ L.val := by
      intro y hy
      obtain ⟨M,mr,ym⟩ := covers y hy
      rw [one,mem_singleton] at mr
      simpa only [mr] using ym
    have below := hit.trans (card_le_card sub)
    have b := num_cost (a := (S ∩ L.val).card) (b := 0) (each L) (by decide)
      k3 k6 (by simpa using below)
    have d := card_le_card (pin L lr)
    rw [card_powersetCard] at d
    exact (by simpa using b : _ ≤ (S ∩ L.val).card.choose 2).trans d
  · have two : R.card = 2 := by omega
    obtain ⟨L,M,ne,eq⟩ := card_eq_two.mp two
    have lr : L ∈ R := by rw [eq]; simp
    have mr : M ∈ R := by rw [eq]; simp
    have dis := (proper L M ne ((mem_filter.mp lr).2.trans (mem_filter.mp mr).2.symm)).2
    have sub : S.filter (fun x => v ∈ used c x) ⊆ (S ∩ L.val) ∪ (S ∩ M.val) := by
      intro x hx
      obtain ⟨J,jr,xj⟩ := covers x hx
      rw [eq,mem_insert,mem_singleton] at jr
      rcases jr with rfl | rfl
      · exact mem_union_left _ xj
      · exact mem_union_right _ xj
    have below := hit.trans ((card_le_card sub).trans (card_union_le _ _))
    have ps : Disjoint ((S ∩ L.val).powersetCard 2) ((S ∩ M.val).powersetCard 2) := by
      apply disjoint_left.mpr
      intro P pl pm
      obtain ⟨sl,card⟩ := mem_powersetCard.mp pl
      obtain ⟨sm,_⟩ := mem_powersetCard.mp pm
      obtain ⟨x,xp⟩ := card_pos.mp (by omega : 0 < P.card)
      exact disjoint_left.mp dis (mem_inter.mp (sl xp)).2 (mem_inter.mp (sm xp)).2
    have b := card_le_card (union_subset (pin L lr) (pin M mr))
    rw [card_union_of_disjoint ps,card_powersetCard,card_powersetCard] at b
    exact (num_cost (each L) (each M) k3 k6 below).trans b

theorem sum_internal (c : T → Fin 13) (lin : Linear T) (S : Line) (V : Finset (Fin 13)) :
    (∑ v ∈ V, (internal c S v).card) ≤ S.card.choose 2 := by
  have apart : (V : Set (Fin 13)).PairwiseDisjoint (internal c S) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro P pa pb
    obtain ⟨p2,L,cl,pl⟩ := mem_filter.mp pa
    obtain ⟨_,M,cm,pm⟩ := mem_filter.mp pb
    have eq : L = M := by
      apply Subtype.ext
      by_contra nm
      have low := card_le_card (subset_inter pl pm)
      have v := lin L.val L.property M.val M.property nm
      have p := (mem_powersetCard.mp p2).2
      omega
    exact ne (cl.symm.trans (eq ▸ cm))
  have sub : V.biUnion (internal c S) ⊆ S.powersetCard 2 := by
    intro L h
    obtain ⟨_,_,p⟩ := mem_biUnion.mp h
    exact (mem_filter.mp p).1
  rw [← card_biUnion apart,← card_powersetCard]
  exact card_le_card sub

end EFL13M34Double
