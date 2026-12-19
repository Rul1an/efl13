module
public import EFL13.M30Two.Normal
@[expose] public section
namespace EFLM29Three
open Finset EFL13Geometry EFLThreeFivesM25 EFLM30Two EFLMixedPairs
def xors (A B : Line) := (A \ B) ∪ (B \ A)
theorem xor_size (A B : Line) : (xors A B).card + 2*(A ∩ B).card = A.card + B.card := by
  have dis : Disjoint (A \ B) (B \ A) := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  have a := card_sdiff_add_card_inter A B
  have b := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at b
  rw [xors,card_union_of_disjoint dis]
  omega
theorem deg3 {A B C : Line} (ab : A≠B) (ac : A≠C) (bc : B≠C) (x : Point) :
    deg ({A,B,C} : Family) x = (decide (x∈A)).toNat + (decide (x∈B)).toNat + (decide (x∈C)).toNat := by
  have pair := degree_pair_family bc x
  have notA : A ∉ ({B,C} : Family) := by simp [ab,ac]
  have no : A ∉ incident ({B,C} : Family) x := fun h => notA (mem_filter.mp h).1
  unfold deg incident at *
  rw [filter_insert]
  by_cases a : x ∈ A <;> simp [a,no,pair,Nat.add_comm,Nat.add_assoc]
theorem symmetric3 {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {A B C : Line} (ab : A≠B) (ac : A≠C) (bc : B≠C) (eq : cuts Q = {A,B,C}) :
    oddSites (pairs Q) = xors (xors A B) C := by
  ext x
  have par := even_iff g cap x
  rw [eq,deg3 ab ac bc] at par
  simp only [oddSites,mem_filter,mem_univ,true_and,par,xors,mem_union,mem_sdiff]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [a,b,c]
theorem odd_count {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {A B C : Line} (ab : A≠B) (ac : A≠C) (bc : B≠C) (eq : cuts Q = {A,B,C}) :
    (oddSites (pairs Q)).card ∈ ([6,8,10,12] : List Nat) := by
  have qa : A ∈ cuts Q := eq ▸ mem_insert_self _ _
  have qb : B ∈ cuts Q := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have qc : C ∈ cuts Q := eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have sA : A.card=4 := (mem_filter.mp qa).2
  have sB : B.card=4 := (mem_filter.mp qb).2
  have sC : C.card=4 := (mem_filter.mp qc).2
  have h1 := g.linear _ (mem_filter.mp qa).1 _ (mem_filter.mp qb).1 ab
  have h2 := g.linear _ (mem_filter.mp qa).1 _ (mem_filter.mp qc).1 ac
  have h3 := g.linear _ (mem_filter.mp qb).1 _ (mem_filter.mp qc).1 bc
  have inc : xors A B ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x h
    obtain ⟨hit,z⟩ := mem_inter.mp h
    rcases mem_union.mp hit with a | b
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_sdiff.mp a).1,z⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_sdiff.mp b).1,z⟩)
  have bnd := (card_le_card inc).trans (card_union_le _ _)
  have first := xor_size A B
  have second := xor_size (xors A B) C
  rw [symmetric3 g cap ab ac bc eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega
end EFLM29Three
