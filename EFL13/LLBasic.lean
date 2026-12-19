module
public import EFL13.BKWResult
public import Mathlib.Data.Fintype.Card
@[expose] public section

/-!
# Long-line setup on thirteen points

`Space F`: a complete linear space on `Fin 13`. For a line `L` the precoloured lines are
`Hp F L` (the line `L` itself and every line with at least two points off `L`); they split into
`Out` (lines missing `L`) and `Anc` (anchored lines meeting `L`). All other lines are the cross
pairs `{a, x}` with `a ∈ L`, `x ∉ L`; they form the bipartite edge set `E F L`.
-/

open Finset

namespace LL

abbrev P := Fin 13
abbrev Line := Finset P

structure Space (F : Finset Line) : Prop where
  size : ∀ M ∈ F, 2 ≤ M.card
  linear : ∀ M ∈ F, ∀ N ∈ F, M ≠ N → (M ∩ N).card ≤ 1
  complete : ∀ x y : P, x ≠ y → ∃ M ∈ F, x ∈ M ∧ y ∈ M

theorem countVia {α β : Type*} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    (has : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (uniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, R a b → R a' b → a = a') : s.card ≤ t.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · simp
  obtain ⟨b0, -, -⟩ := has a0 ha0
  have : Nonempty β := ⟨b0⟩
  choose! f hf using has
  exact card_le_card_of_injOn f (fun a ha => (hf a ha).1)
    (fun a ha a' ha' e => uniq a ha a' ha' (f a) (hf a ha).1 (hf a ha).2 (e ▸ (hf a' ha').2))

variable {F : Finset Line}

theorem Space.eq (g : Space F) {M N : Line} (hM : M ∈ F) (hN : N ∈ F) {x y : P} (hxy : x ≠ y)
    (xM : x ∈ M) (yM : y ∈ M) (xN : x ∈ N) (yN : y ∈ N) : M = N := by
  by_contra h
  have h1 := g.linear M hM N hN h
  have h2 : ({x, y} : Finset P) ⊆ M ∩ N := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_inter.2 ⟨xM, xN⟩
    · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨yM, yN⟩
  have h3 := card_le_card h2
  rw [card_pair hxy] at h3
  omega

/-- A canonical point of a nonempty set. -/
def pick (s : Finset P) : P := if h : s.Nonempty then s.min' h else 0

theorem pick_mem {s : Finset P} (h : s.Nonempty) : pick s ∈ s := by
  unfold pick
  split
  · exact min'_mem _ _
  · contradiction

theorem pick_singleton (a : P) : pick {a} = a := by
  unfold pick
  split
  · exact min'_singleton a
  · exact absurd (singleton_nonempty a) ‹_›

variable (F) (L : Line)

def Hp : Finset Line := F.filter (fun M => M = L ∨ 2 ≤ (M \ L).card)
def Out : Finset Line := F.filter (fun M => Disjoint M L)
def Anc : Finset Line := F.filter (fun M => M ≠ L ∧ ¬ Disjoint M L ∧ 2 ≤ (M \ L).card)
/-- Lines of `S` through `p`. -/
def thru (S : Finset Line) (p : P) : Finset Line := S.filter (p ∈ ·)
def r (a : P) : ℕ := (thru (Anc F L) a).card
def o (x : P) : ℕ := (thru (Out F L) x).card
def cols (c : Line → Fin 13) (p : P) : Finset (Fin 13) := (thru (Hp F L) p).image c
def E : Finset (P × P) := (L ×ˢ (univ \ L)).filter (fun e => ({e.1, e.2} : Line) ∈ F)

variable {F L}

theorem mem_thru {S : Finset Line} {p : P} {M : Line} : M ∈ thru S p ↔ M ∈ S ∧ p ∈ M :=
  mem_filter

theorem mem_E {a x : P} : (a, x) ∈ E F L ↔ a ∈ L ∧ x ∉ L ∧ ({a, x} : Line) ∈ F := by
  simp [E, and_assoc]

theorem meet_le (g : Space F) (hL : L ∈ F) {M : Line} (hM : M ∈ F) (ne : M ≠ L) :
    (M ∩ L).card ≤ 1 := g.linear M hM L hL ne

theorem out_sdiff {M : Line} (h : M ∈ Out F L) : M \ L = M :=
  sdiff_eq_self_of_disjoint (mem_filter.1 h).2

theorem two_sdiff (g : Space F) {M : Line} (h : M ∈ Anc F L ∪ Out F L) : 2 ≤ (M \ L).card := by
  rcases mem_union.1 h with h | h
  · exact (mem_filter.1 h).2.2.2
  · rw [out_sdiff h]; exact g.size M (mem_filter.1 h).1

theorem anc_disjoint_out : Disjoint (Anc F L) (Out F L) :=
  disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h1).2.2.1 (mem_filter.1 h2).2

theorem out_subset_hp (g : Space F) : Out F L ⊆ Hp F L := fun M h =>
  mem_filter.2 ⟨(mem_filter.1 h).1, Or.inr (by rw [out_sdiff h]; exact g.size M (mem_filter.1 h).1)⟩

theorem anc_subset_hp : Anc F L ⊆ Hp F L := fun _ h =>
  mem_filter.2 ⟨(mem_filter.1 h).1, Or.inr (mem_filter.1 h).2.2.2⟩

/-- A precoloured line other than `L` is anchored or outside. -/
theorem hp_cases {M : Line} (h : M ∈ Hp F L) : M = L ∨ M ∈ Anc F L ∨ M ∈ Out F L := by
  obtain ⟨hF, h⟩ := mem_filter.1 h
  by_cases e : M = L
  · exact Or.inl e
  rcases h with h | h
  · exact absurd h e
  by_cases d : Disjoint M L
  · exact Or.inr (Or.inr (mem_filter.2 ⟨hF, d⟩))
  · exact Or.inr (Or.inl (mem_filter.2 ⟨hF, e, d, h⟩))

/-- A line that is not precoloured is a cross pair. -/
theorem cross_of_not_hp (g : Space F) (hL : L ∈ F) {M : Line} (hM : M ∈ F) (h : M ∉ Hp F L) :
    pick (M ∩ L) ∈ L ∧ pick (M \ L) ∉ L ∧ M = {pick (M ∩ L), pick (M \ L)} ∧
      (pick (M ∩ L), pick (M \ L)) ∈ E F L := by
  have ne : M ≠ L := fun e => h (mem_filter.2 ⟨hM, Or.inl e⟩)
  have lt : (M \ L).card < 2 := by
    by_contra c; exact h (mem_filter.2 ⟨hM, Or.inr (by omega)⟩)
  have m1 := meet_le g hL hM ne
  have tot := card_sdiff_add_card_inter M L
  have sz := g.size M hM
  obtain ⟨y, hy⟩ := card_eq_one.1 (show (M \ L).card = 1 by omega)
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (M ∩ L).card = 1 by omega)
  have aL : a ∈ L := (mem_inter.1 (ha ▸ mem_singleton_self a)).2
  have yL : y ∉ L := (mem_sdiff.1 (hy ▸ mem_singleton_self y)).2
  have eqM : M = {a, y} := by
    ext z
    constructor
    · intro hz
      by_cases zL : z ∈ L
      · have : z ∈ M ∩ L := mem_inter.2 ⟨hz, zL⟩
        rw [ha] at this; simp [mem_singleton.1 this]
      · have : z ∈ M \ L := mem_sdiff.2 ⟨hz, zL⟩
        rw [hy] at this; simp [mem_singleton.1 this]
    · intro hz
      rcases mem_insert.1 hz with rfl | hz
      · exact (mem_inter.1 (ha ▸ mem_singleton_self z)).1
      · rw [mem_singleton.1 hz]; exact (mem_sdiff.1 (hy ▸ mem_singleton_self y)).1
  rw [ha, hy, pick_singleton, pick_singleton]
  exact ⟨aL, yL, eqM, mem_E.2 ⟨aL, yL, eqM ▸ hM⟩⟩

end LL

