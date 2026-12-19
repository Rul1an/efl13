module
public import EFL13.Outer8.Walk
@[expose] public section
namespace EFLOuter8
open Finset
def bulk (F : System) := F.filter (fun b => 3 ≤ b.card)
def fill (S : System) : System :=
  S ∪ ((univ : Finset Pt).powersetCard 2).filter (fun b => ∀ a ∈ S, ¬ b ⊆ a)

structure Space (F : System) : Prop where
  size : ∀ a ∈ F, 2 ≤ a.card ∧ a.card ≤ 4
  linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ b : Block, b.card = 2 → ∃ a ∈ F, b ⊆ a

theorem packed {F : System} (g : Space F) : Packing (bulk F) := by
  constructor
  · intro b m
    obtain ⟨bf,lo⟩ := mem_filter.mp m
    have := (g.size b bf).2
    omega
  · intro a ha b hb
    exact g.linear a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

theorem recover {F : System} (g : Space F) : F = fill (bulk F) := by
  ext b
  constructor
  · intro bf
    by_cases large : 3 ≤ b.card
    · exact mem_union_left _ (mem_filter.mpr ⟨bf,large⟩)
    have two : b.card = 2 := by have := (g.size b bf).1;omega
    refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,?_⟩)
    intro a am sub
    have ne : b ≠ a := by intro eq; have := (mem_filter.mp am).2; subst a; omega
    have clash := g.linear b bf a (mem_filter.mp am).1 ne
    rw [inter_eq_left.mpr sub,two] at clash
    omega
  · intro m
    rcases mem_union.mp m with h | h
    · exact (mem_filter.mp h).1
    obtain ⟨pair,free⟩ := mem_filter.mp h
    have two := (mem_powersetCard.mp pair).2
    obtain ⟨a,af,sub⟩ := g.cover b two
    by_cases big : 3 ≤ a.card
    · exact (free a (mem_filter.mpr ⟨af,big⟩) sub).elim
    have eq : b = a := eq_of_subset_of_card_le sub (by omega)
    exact eq ▸ af

theorem fill_move (p : Equiv.Perm Pt) (S : System) : move p (fill S) = fill (move p S) := by
  classical
  ext c
  let b := c.map p.symm.toEmbedding
  have bc : b.map p.toEmbedding = c := by simp [b,Finset.map_map]
  have sub (a : Block) : b.map p.toEmbedding ⊆ a.map p.toEmbedding ↔ b ⊆ a := Finset.map_subset_map
  have mem (A : System) : c ∈ move p A ↔ b ∈ A := by
    constructor
    · intro m
      obtain ⟨a,ha,e⟩ := mem_image.mp m
      have eq : a = b := Finset.map_injective _ (e.trans bc.symm)
      exact eq ▸ ha
    · intro m
      exact mem_image.mpr ⟨b,m,bc⟩
  have free : (∀ a ∈ move p S, ¬ c ⊆ a) ↔ ∀ a ∈ S, ¬ b ⊆ a := by
    constructor
    · intro h a am bs
      exact h (a.map p.toEmbedding) (mem_image.mpr ⟨a,am,rfl⟩) (bc ▸ (sub a).mpr bs)
    · intro h A Am cs
      obtain ⟨a,am,rfl⟩ := mem_image.mp Am
      exact h a am ((sub a).mp (bc ▸ cs))
  rw [mem]
  simp only [fill,mem_union,mem_filter,mem_powersetCard,subset_univ,true_and,mem,free]
  simp [b]

def high (F : System) : Finset Pt := univ.filter (fun x => 6 ≤ (F.filter (x ∈ ·)).card)
theorem high_map (p : Equiv.Perm Pt) (F : System) : high (move p F) = (high F).map p.toEmbedding := by
  classical
  have localEq (x : Pt) : (move p F).filter (p x ∈ ·) = move p (F.filter (x ∈ ·)) := by
    ext a
    constructor
    · intro h
      obtain ⟨mem,inc⟩ := mem_filter.mp h
      obtain ⟨b,bf,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bf,by simpa using inc⟩,rfl⟩
    · intro h
      obtain ⟨b,m,rfl⟩ := mem_image.mp h
      obtain ⟨bf,xb⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_image.mpr ⟨b,bf,rfl⟩,by simpa using xb⟩
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  have memMap : p x ∈ (high F).map p.toEmbedding ↔ x ∈ high F := Finset.mem_map' _
  rw [memMap]
  change ((p x ∈ high (move p F)) ↔ x ∈ high F)
  simp only [high,mem_filter,mem_univ,true_and,localEq]
  rw [move,card_image_of_injective _ (Finset.map_injective _)]
end EFLOuter8
