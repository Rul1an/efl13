module
public import EFL13.Rank5Local.K8Shape
@[expose] public section

namespace EFLK8Third
open Finset EFLK8Transport EFLK8Rows EFLK8Rows.Matchings EFLK8Second EFLMask

def Step (r s w : Nat) (children : List Nat) : Prop :=
  ∃ p, Function.Injective (vertexAt p) ∧ moveWord p r = r ∧ moveWord p s = s ∧ moveWord p w ∈ children

theorem extractStep {rows : List Entry} (test : rows.all (EFLK8Node.good [r,s] cs) = true)
    (member : w ∈ rows.map Prod.fst) : Step r s w cs := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  have hh := List.all_eq_true.mp test _ he
  simp only [EFLK8Node.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem,
    move,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hh
  exact ⟨e.2.2,hh.1.1.1,hh.1.1.2.1,hh.1.1.2.2,hh.1.2.symm ▸ hh.2⟩

def gate (r s : Nat) (b : Matching) : Bool :=
  let x := decode 28 r
  let y := decode 28 s
  decide (y.card ≤ b.card ∧ Disjoint x b ∧ Disjoint y b ∧ 8 ≤ x.card+y.card+b.card+4)

theorem covered {keys : List Nat} (cov : catalogue.all (fun b => !gate r s b || keys.contains (mask b)) = true)
    (ok : Admissible ms) (root : ms[0]?.getD 0 = r) (second : ms[1]?.getD 0 = s)
    (total : 8 ≤ ∑ i : Fin 4, (bits ms i).card) : ms[2]?.getD 0 ∈ keys := by
  have x : bits ms 0 = decode 28 r := congrArg (decode 28) root
  have y : bits ms 1 = decode 28 s := congrArg (decode 28) second
  have max4 := EFLK8LineCount.holes_card ok 3
  rw [Fin.sum_univ_four] at total
  have apt : gate r s (bits ms 2) = true := by
    apply decide_eq_true
    rw [← x,← y]
    exact ⟨ok.sorted (show (1 : Fin 4) ≤ 2 by decide),ok.separate 0 2 (by decide),ok.separate 1 2 (by decide),by omega⟩
  have rel := List.all_eq_true.mp cov _ (covers ms ok 2)
  rw [apt] at rel
  have idx : (2 : Fin 4).val = (2 : Nat) := rfl
  have small : ms[2]?.getD 0 < 2^28 := ok.bounded 2
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem,bits,idx,mask_decode small] using rel

end EFLK8Third
