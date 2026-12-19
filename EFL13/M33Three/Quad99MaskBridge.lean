module
public import EFL13.M33Three.Quad99MaskStars
public import ClaudeM36.QSide
@[expose] public section
namespace EFLTwoQuadTypes.MaskStars
open EFL13RankSixCatalogue EFL13M33Stars ClaudeM36 Finset

private theorem card_num (m : Nat) :
    (line m).card = (List.finRange 13).countP (fun i => m.testBit i.val) := by
  unfold line
  rw [← List.toFinset_finRange 13]
  simpa only [Bool.decide_eq_true] using
    (List.nodup_finRange 13).card_eq_countP (P := fun i => m.testBit i.val = true)

theorem erased {m : Nat} {p : Fin 13} (h : p ∈ line m) :
    line (m ^^^ 2^p.val) = (line m).erase p := by
  ext x
  rw [mem_line,mem_erase,mem_line,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases eq : x = p
  · subst x
    simp [mem_line.mp h]
  · have ne : p.val ≠ x.val := fun e => eq (Fin.ext e.symm)
    simp [eq,ne]

theorem decode_ends (p : Fin 13) (r : List Nat) :
    decoded (ends p.val r) = starOf (decoded r) p := by
  ext s
  simp only [decoded,ends,starOf,triples,mem_image,List.mem_toFinset,List.mem_map,
    List.mem_filter,mem_filter,outsidePair,Bool.and_eq_true,beq_iff_eq,← card_num]
  constructor
  · rintro ⟨_,⟨m,⟨hm,hp,h3⟩,rfl⟩,rfl⟩
    exact ⟨line m,⟨⟨⟨m,hm,rfl⟩,h3⟩,mem_line.mpr hp⟩,(erased (mem_line.mpr hp)).symm⟩
  · rintro ⟨_,⟨⟨⟨m,hm,rfl⟩,h3⟩,hp⟩,rfl⟩
    exact ⟨_,⟨m,⟨hm,mem_line.mp hp,h3⟩,rfl⟩,erased hp⟩

private theorem disjoint_of_mem {xs : List Nat}
    (pw : xs.Pairwise (fun a b => Disjoint (line a) (line b))) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : line a ≠ line b) : Disjoint (line a) (line b) := by
  induction xs with
  | nil => simp at ha
  | cons m xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp ha with heqa | htailA
    · subst a
      rcases List.mem_cons.mp hb with heqb | htailB
      · subst b; exact (ne rfl).elim
      · exact first _ htailB
    · rcases List.mem_cons.mp hb with heqb | htailB
      · subst b; exact (first _ htailA).symm
      · exact ih tail htailA htailB

theorem physical_star {p : Fin 13} {r : List Nat}
    (ok : apart (ends p.val r) = true) : StarIso.Star (starOf (decoded r) p) := by
  constructor
  · intro e he
    obtain ⟨T,ht,rfl⟩ := mem_image.mp he
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    rw [card_erase_of_mem hp, (mem_filter.mp ht).2]
  · intro e he f hf ne
    rw [← decode_ends] at he hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact disjoint_of_mem (decoded_apart ok) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne

theorem stars0 (r) (hr : r ∈ roots0) : StarIso.Star (starOf (decoded r) 8) :=
  physical_star (List.all_eq_true.mp all0 r hr)
theorem stars1 (r) (hr : r ∈ roots1) : StarIso.Star (starOf (decoded r) 7) :=
  physical_star (List.all_eq_true.mp all1 r hr)
end EFLTwoQuadTypes.MaskStars
