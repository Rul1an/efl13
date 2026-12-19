module
public import EFL13.MixedHall.Row
@[expose] public section

namespace EFLMixedHall
open Finset EFL13Geometry EFLMixedPairs EFLM34Overlap EFLM36Star

/-- Pair the triples and give each of at most three longer lines its own colour. -/
theorem palette {Q : Family} (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 6)
    (few : count Q 3 ≤ 20) (long : (Q.filter (4 ≤ ·.card)).card ≤ 3) :
    ∃ c, Valid (bulk Q) c ∧ PairFib (bulk Q) c ∧ Weight (bulk Q) c := by
  classical
  let T := Q.filter (·.card = 3)
  let H := Q.filter (4 ≤ ·.card)
  obtain ⟨col,proper,pairs⟩ := EFL13TriplePalette.triples_paired 10 (by decide) T
    (fun L l M m => lin L (mem_filter.mp l).1 M (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2) few
  let idx := Fintype.equivFin ↥H
  let c (L : Line) := if t : L ∈ T then (col ⟨L,t⟩).val else if h : L ∈ H then 10+(idx ⟨L,h⟩).val else 0
  have split (L) (l : L ∈ bulk Q) : L ∈ T ∨ L ∈ H := by
    obtain ⟨m,sz⟩ := mem_filter.mp l
    by_cases t : L.card=3
    · exact .inl (mem_filter.mpr ⟨m,t⟩)
    · exact .inr (mem_filter.mpr ⟨m,by omega⟩)
  have byT (L) (t : L ∈ T) : c L = (col ⟨L,t⟩).val := dite_eq_left t
  have byH (L) (h : L ∈ H) : c L = 10+(idx ⟨L,h⟩).val := by
    have ne : L ∉ T := fun t => by have := (mem_filter.mp t).2; have := (mem_filter.mp h).2; omega
    simp [c,ne,h]
  have low (L) (t : L ∈ T) : c L < 10 := (byT L t) ▸ (col ⟨L,t⟩).isLt
  have high (L) (h : L ∈ H) : 10 ≤ c L := by rw [byH L h]; omega
  have inject (L) (l : L ∈ H) (M) (m : M ∈ bulk Q) (eq : c L = c M) : L=M := by
    rcases split M m with t|h
    · have := high L l; have := low M t; omega
    · rw [byH L l,byH M h] at eq
      exact congrArg Subtype.val (idx.injective (Fin.ext (Nat.add_left_cancel eq)))
  have fib : PairFib (bulk Q) c := by
    intro L l M m N n lm ln
    rcases split L l with t|h
    · rcases split M m with v|h
      · rcases split N n with u|h
        · rw [byT L t,byT M v] at lm
          rw [byT L t,byT N u] at ln
          rcases pairs ⟨L,t⟩ ⟨M,v⟩ ⟨N,u⟩ (Fin.ext lm) (Fin.ext ln) with e|e|e
          · exact .inl (congrArg Subtype.val e)
          · exact .inr (.inl (congrArg Subtype.val e))
          · exact .inr (.inr (congrArg Subtype.val e))
        · exact .inr (.inl (inject _ h _ l ln.symm).symm)
      · exact .inl (inject _ h _ l lm.symm).symm
    · exact .inl (inject _ h _ m lm)
  refine ⟨c,⟨?_,?_⟩,fib,?_⟩
  · intro L l
    rcases split L l with t|h
    · exact (low L t).trans (by decide)
    · rw [byH L h]
      have a : (idx ⟨L,h⟩).val < H.card := by simpa using (idx ⟨L,h⟩).isLt
      change H.card ≤ 3 at long;omega
  · intro L l M m diff hit eq
    rcases split L l with t|h
    · rcases split M m with u|h
      · rw [byT L t,byT M u] at eq
        exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (proper ⟨L,t⟩ ⟨M,u⟩
          (fun e => diff (congrArg Subtype.val e)) (Fin.ext eq)).2)
      · exact diff (inject _ h _ l eq.symm).symm
    · exact diff (inject _ h _ m eq)
  · intro B
    let A := (bulk Q).filter (fun L => c L ∈ B)
    have maps (L) (l : L ∈ A) : c L ∈ B := (mem_filter.mp l).2
    have each (k : Nat) (kb : k ∈ B) :
        (∑ L ∈ A.filter (fun L => c L=k), L.card) ≤ 6 := by
      let F := A.filter (fun L => c L=k)
      have proj (L) (l : L ∈ F) : L ∈ bulk Q ∧ c L=k :=
        ⟨(mem_filter.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2⟩
      by_cases small : k<10
      · have num := short_color_classes fib ({k} : Finset Nat)
        have sz : F.card ≤ 2 := by
          apply (card_le_card (t := (bulk Q).filter (fun L => c L ∈ ({k} : Finset Nat))) ?_).trans
            (by simpa using num)
          intro L l;exact mem_filter.mpr ⟨(proj L l).1,mem_singleton.mpr (proj L l).2⟩
        have tri (L) (l : L ∈ F) : L.card=3 := by
          rcases split L (proj L l).1 with t|h
          · exact (mem_filter.mp t).2
          · have := high L h; have := (proj L l).2; omega
        change (∑ L ∈ F,L.card) ≤ 6
        rw [sum_congr rfl tri,sum_const,nsmul_eq_mul,Nat.cast_id]
        omega
      · have sz : F.card ≤ 1 := card_le_one.mpr (by
          intro L l M m
          rcases split L (proj L l).1 with t|h
          · have := low L t; have := (proj L l).2; omega
          · exact inject _ h _ (proj M m).1 ((proj L l).2.trans (proj M m).2.symm))
        have lim : (∑ L ∈ F,L.card) ≤ ∑ _L ∈ F, 6 :=
          sum_le_sum (fun L l => cap L (mem_filter.mp (proj L l).1).1)
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at lim
        change (∑ L ∈ F,L.card) ≤ 6
        omega
    have sum := sum_fiberwise_of_maps_to maps (fun L => L.card)
    change (∑ L ∈ A,L.card) ≤ 6*B.card
    rw [← sum]
    exact (sum_le_sum each).trans_eq (by simp [Nat.mul_comm])
end EFLMixedHall
