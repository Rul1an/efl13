module
public import EFL13.M33Three.StarPartitions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Algebra.Group.Action.Defs
@[expose] public section

/-!
# Sterren met dezelfde randtypen zijn conjugaat (toepassing van `EFLStarPartitions.iso`)

Een ster is een verzameling `E` van paarsgewijs disjuncte tweepuntsverzamelingen op `Fin 13`.
Een kleuring `col : Fin 13 → Fin 5` (O, A, B, I en het centrum). De **blokken** van `E` zijn de randen
van `E` en de singletons van de onbedekte punten; het type van een blok is de multiset van zijn kleuren.

`conjugate`: hebben twee gekleurde sterren dezelfde kleurklassegroottes en dezelfde multiset van
randtypen, dan is er een permutatie σ met `col' ∘ σ = col` die `E` op `E'` afbeeldt.
-/

namespace ClaudeM36.StarIso
open Finset

abbrev P := Fin 13
abbrev Edges := Finset (Finset P)

/-- Een ster: tweepuntsranden, paarsgewijs disjunct. -/
structure Star (E : Edges) : Prop where
  two : ∀ e ∈ E, e.card = 2
  disj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e f

def cov (E : Edges) (x : P) : Finset P := (E.filter (fun e => x ∈ e)).biUnion id
def part (E : Edges) (x : P) : Finset P := if cov E x = ∅ then {x} else cov E x
def typ (col : P → Fin 5) (b : Finset P) : Multiset (Fin 5) := b.val.map col
def unc (E : Edges) : Finset P := univ.filter (fun x => ∀ e ∈ E, x ∉ e)
def blocks (E : Edges) : Finset (Finset P) := E ∪ (unc E).image (fun x => {x})
def kind (col : P → Fin 5) (E : Edges) (b : Finset P) : Option (Multiset (Fin 5)) :=
  if b ∈ blocks E then some (typ col b) else none

section
variable {E : Edges} (S : Star E)
include S

theorem cov_of_mem {e : Finset P} (he : e ∈ E) {x : P} (hx : x ∈ e) : cov E x = e := by
  have : E.filter (fun f => x ∈ f) = {e} := by
    ext f
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hf, hxf⟩
      by_contra ne
      exact Finset.disjoint_left.mp (S.disj f hf e he ne) hxf hx
    · rintro rfl
      exact ⟨he, hx⟩
  simp [cov, this]

omit S in
theorem cov_of_unc {x : P} (hx : ∀ e ∈ E, x ∉ e) : cov E x = ∅ := by
  have : E.filter (fun f => x ∈ f) = ∅ := filter_eq_empty_iff.mpr (fun f hf => hx f hf)
  simp [cov, this]

theorem part_of_mem {e : Finset P} (he : e ∈ E) {x : P} (hx : x ∈ e) : part E x = e := by
  have hc := cov_of_mem S he hx
  have ne : e ≠ ∅ := by
    intro h
    rw [h] at hx
    simp at hx
  simp [part, hc, ne]

omit S in
theorem part_of_unc {x : P} (hx : ∀ e ∈ E, x ∉ e) : part E x = {x} := by
  simp [part, cov_of_unc hx]

theorem mem_part (x : P) : x ∈ part E x := by
  by_cases h : ∃ e ∈ E, x ∈ e
  · obtain ⟨e, he, hx⟩ := h
    rw [part_of_mem S he hx]
    exact hx
  · push Not at h
    rw [part_of_unc h]
    exact mem_singleton_self x

theorem part_mem (x : P) : part E x ∈ blocks E := by
  by_cases h : ∃ e ∈ E, x ∈ e
  · obtain ⟨e, he, hx⟩ := h
    rw [part_of_mem S he hx]
    exact mem_union_left _ he
  · push Not at h
    rw [part_of_unc h]
    exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, h⟩, rfl⟩)

theorem part_eq_iff {b : Finset P} (hb : b ∈ blocks E) (x : P) : part E x = b ↔ x ∈ b := by
  constructor
  · rintro rfl
    exact mem_part S x
  · intro hx
    rcases mem_union.mp hb with he | hs
    · exact part_of_mem S he hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
      rw [mem_singleton.mp hx]
      exact part_of_unc (mem_filter.mp hy).2

theorem disjoint_blocks : Disjoint E ((unc E).image (fun x => {x})) := by
  refine Finset.disjoint_left.mpr ?_
  intro b hb hs
  obtain ⟨y, _, rfl⟩ := mem_image.mp hs
  have := S.two _ hb
  simp at this

theorem covered_card : (E.biUnion id).card = 2 * E.card := by
  have h : (E.biUnion id).card = ∑ e ∈ E, (id e).card :=
    card_biUnion (fun e he f hf ne => S.disj e he f hf ne)
  rw [h]
  simp only [id]
  rw [sum_congr rfl (fun e he => S.two e he), sum_const, smul_eq_mul, mul_comm]

omit S in
theorem unc_eq : unc E = univ \ E.biUnion id := by
  ext x
  simp only [unc, mem_filter, mem_univ, true_and, mem_sdiff, mem_biUnion, id, not_exists, not_and]

theorem unc_card : (unc E).card = 13 - 2 * E.card := by
  rw [unc_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, covered_card S]

theorem blocks_card : (blocks E).card = E.card + (13 - 2 * E.card) := by
  rw [blocks, card_union_of_disjoint (disjoint_blocks S),
    card_image_of_injective _ (fun x y h => by simpa using h), unc_card S]

/-- Kleurtelling binnen de bedekte punten. -/
theorem covered_colour (col : P → Fin 5) (c : Fin 5) :
    ((E.biUnion id).filter (fun x => col x = c)).card = ∑ e ∈ E, (typ col e).count c := by
  rw [filter_biUnion, card_biUnion]
  · refine sum_congr rfl (fun e _ => ?_)
    simp only [id, typ, Multiset.count_map]
    rw [← Finset.filter_val, Finset.card_val]
    congr 1
    ext x
    simp [eq_comm]
  · intro e he f hf ne
    exact disjoint_filter_filter (S.disj e he f hf ne)

theorem unc_colour (col : P → Fin 5) (c : Fin 5) :
    ((unc E).filter (fun x => col x = c)).card + ∑ e ∈ E, (typ col e).count c =
      (univ.filter (fun x => col x = c)).card := by
  rw [← covered_colour S col c, unc_eq, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  · exact disjoint_filter_filter sdiff_disjoint

end

theorem sum_typ (col : P → Fin 5) (E : Edges) (f : Multiset (Fin 5) → ℕ) :
    ∑ e ∈ E, f (typ col e) = ((E.val.map (typ col)).map f).sum := by
  rw [Multiset.map_map]
  rfl

theorem count_typ (col : P → Fin 5) (E : Edges) (m : Multiset (Fin 5)) :
    (E.filter (fun e => typ col e = m)).card = (E.val.map (typ col)).count m := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1
  ext e
  simp [eq_comm]

/-- **Conjugatie.** Zelfde kleurklassen en zelfde multiset van randtypen ⇒ kleurbewarende σ met σ(E) = E'. -/
theorem conjugate {col col' : P → Fin 5} {E E' : Edges} (S : Star E) (S' : Star E')
    (classes : ∀ c, (univ.filter (fun x => col x = c)).card = (univ.filter (fun x => col' x = c)).card)
    (types : E.val.map (typ col) = E'.val.map (typ col')) :
    ∃ σ : Equiv.Perm P, (∀ x, col' (σ x) = col x) ∧ E.image (fun e => e.map σ.toEmbedding) = E' := by
  classical
  have cardE : E.card = E'.card := by
    have := congrArg Multiset.card types
    simpa using this
  -- uncovered colour counts agree
  have uncc : ∀ c, ((unc E).filter (fun x => col x = c)).card =
      ((unc E').filter (fun x => col' x = c)).card := by
    intro c
    have h1 := unc_colour S col c
    have h2 := unc_colour S' col' c
    have hs : ∑ e ∈ E, (typ col e).count c = ∑ e ∈ E', (typ col' e).count c := by
      rw [sum_typ col E (fun m => m.count c), sum_typ col' E' (fun m => m.count c), types]
    rw [classes c] at h1
    omega
  -- block counts per kind
  have single : ∀ (F : Edges) (cl : P → Fin 5) (m : Multiset (Fin 5)),
      (((unc F).image (fun x => {x})).filter (fun b => typ cl b = m)).card =
        ((unc F).filter (fun x => ({cl x} : Multiset (Fin 5)) = m)).card := by
    intro F cl m
    rw [filter_image, card_image_of_injective _ (fun x y h => by simpa using h)]
    rfl
  have blockKind : ∀ (F : Edges) (SF : Star F) (cl : P → Fin 5) (m : Multiset (Fin 5)),
      ((blocks F).filter (fun b => typ cl b = m)).card =
        (F.val.map (typ cl)).count m + ((unc F).filter (fun x => ({cl x} : Multiset (Fin 5)) = m)).card := by
    intro F SF cl m
    rw [blocks, filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_blocks SF)),
      count_typ, single]
  have singles : ∀ m : Multiset (Fin 5), ((unc E).filter (fun x => ({col x} : Multiset (Fin 5)) = m)).card =
      ((unc E').filter (fun x => ({col' x} : Multiset (Fin 5)) = m)).card := by
    intro m
    by_cases hm : ∃ c, m = {c}
    · obtain ⟨c, rfl⟩ := hm
      have e1 : (unc E).filter (fun x => ({col x} : Multiset (Fin 5)) = {c}) = (unc E).filter (fun x => col x = c) := by
        ext x; simp
      have e2 : (unc E').filter (fun x => ({col' x} : Multiset (Fin 5)) = {c}) = (unc E').filter (fun x => col' x = c) := by
        ext x; simp
      rw [e1, e2, uncc c]
    · push Not at hm
      have e1 : (unc E).filter (fun x => ({col x} : Multiset (Fin 5)) = m) = ∅ :=
        filter_eq_empty_iff.mpr (fun x _ h => hm (col x) h.symm)
      have e2 : (unc E').filter (fun x => ({col' x} : Multiset (Fin 5)) = m) = ∅ :=
        filter_eq_empty_iff.mpr (fun x _ h => hm (col' x) h.symm)
      rw [e1, e2]
  have counts : ∀ k, Fintype.card {b // kind col E b = k} = Fintype.card {d // kind col' E' d = k} := by
    intro k
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases k with
    | none =>
      have h : ∀ (F : Edges) (cl : P → Fin 5), univ.filter (fun b => kind cl F b = none) = univ \ blocks F := by
        intro F cl
        ext b
        simp [kind]
      rw [h, h, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        blocks_card S, blocks_card S', cardE]
    | some m =>
      have h : ∀ (F : Edges) (cl : P → Fin 5), univ.filter (fun b => kind cl F b = some m) =
          (blocks F).filter (fun b => typ cl b = m) := by
        intro F cl
        ext b
        simp [kind]
      rw [h, h, blockKind E S, blockKind E' S', types, singles]
  have inner : ∀ (F : Edges) (SF : Star F) (cl : P → Fin 5) (b : Finset P) (hb : b ∈ blocks F) (c : Fin 5),
      Fintype.card {x : {x // part F x = b} // cl x.val = c} = (typ cl b).count c := by
    intro F SF cl b hb c
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => part F x = b) (fun x => cl x = c)),
      Fintype.card_subtype]
    simp only [typ, Multiset.count_map]
    rw [← Finset.filter_val, Finset.card_val]
    congr 1
    ext x
    simp [part_eq_iff SF hb, eq_comm]
  have empty : ∀ (F : Edges) (SF : Star F) (cl : P → Fin 5) (b : Finset P) (hb : b ∉ blocks F) (c : Fin 5),
      Fintype.card {x : {x // part F x = b} // cl x.val = c} = 0 := by
    intro F SF cl b hb c
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨⟨x, hx⟩, _⟩ => hb (hx ▸ part_mem SF x)⟩
  have inside : ∀ b d, kind col E b = kind col' E' d → ∀ c,
      Fintype.card {x : {x // part E x = b} // col x.val = c} =
      Fintype.card {y : {y // part E' y = d} // col' y.val = c} := by
    intro b d hk c
    by_cases hb : b ∈ blocks E
    · have hd : d ∈ blocks E' := by
        by_contra hd
        simp [kind, hb, hd] at hk
      have ht : typ col b = typ col' d := by simpa [kind, hb, hd] using hk
      rw [inner E S col b hb c, inner E' S' col' d hd c, ht]
    · have hd : d ∉ blocks E' := by
        intro hd
        simp [kind, hb, hd] at hk
      rw [empty E S col b hb c, empty E' S' col' d hd c]
  obtain ⟨blk, σ, hk, hp, hc⟩ :=
    EFLStarPartitions.iso (part E) (part E') (kind col E) (kind col' E') col col' counts inside
  refine ⟨σ, hc, ?_⟩
  have sub : E.image (fun e => e.map σ.toEmbedding) ⊆ E' := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    have ke : kind col E e = some (typ col e) := by simp [kind, blocks, he]
    have kb : kind col' E' (blk e) = some (typ col e) := (hk e).trans ke
    have bmem : blk e ∈ blocks E' := by
      by_contra h
      simp [kind, h] at kb
    have bt : typ col' (blk e) = typ col e := by simpa [kind, bmem] using kb
    have bc : (blk e).card = 2 := by
      have := congrArg Multiset.card bt
      simp only [typ, Multiset.card_map, Finset.card_val] at this
      rw [this, S.two e he]
    have inE' : blk e ∈ E' := by
      rcases mem_union.mp bmem with h | h
      · exact h
      · obtain ⟨y, _, hy⟩ := mem_image.mp h
        rw [← hy] at bc
        simp at bc
    have msub : e.map σ.toEmbedding ⊆ blk e := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      have h1 : part E' (σ x) = blk e := by rw [hp x, part_of_mem S he hx]
      exact h1 ▸ mem_part S' (σ x)
    have : e.map σ.toEmbedding = blk e :=
      eq_of_subset_of_card_le msub (by rw [card_map, S.two e he, bc])
    rw [this]
    exact inE'
  refine eq_of_subset_of_card_le sub ?_
  rw [card_image_of_injective _ (fun a b h => map_injective _ h), cardE]

end ClaudeM36.StarIso
