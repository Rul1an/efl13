module
public import EFL13.Rank5Local.K8Orbit
public import EFL13.Rank5Local.K8Matchings
@[expose] public section

namespace EFLK8Second
open Finset EFLK8Transport EFLK8Rows EFLK8Rows.Matchings EFLMask

abbrev Entry := Nat × Nat × Nat
def good (root : Nat) (children : List Nat) (e : Entry) : Bool :=
  decide (Function.Injective (vertexAt e.2.2)) && moveWord e.2.2 root == root &&
  moveWord e.2.2 e.1 == e.2.1 && children.contains e.2.1

def HasRoute (root w : Nat) (children : List Nat) : Prop :=
  ∃ p, Function.Injective (vertexAt p) ∧ moveWord p root = root ∧ moveWord p w ∈ children

theorem extractRoute {rows : List Entry} (h : rows.all (good r cs) = true)
    (member : w ∈ rows.map Prod.fst) : HasRoute r w cs := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  have hh := List.all_eq_true.mp h e he
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at hh
  exact ⟨e.2.2,hh.1.1.1,hh.1.1.2,hh.1.2.symm ▸ hh.2⟩

def eligible (r : Nat) (B : Matching) :=
  decide ((decode 28 r).card ≤ B.card ∧ Disjoint (decode 28 r) B)

theorem coveredWord {keys : List Nat} (cov : catalogue.all (fun B => !eligible r B || keys.contains (mask B)) = true)
    (ok : Admissible ms) (root : ms[0]?.getD 0 = r) : ms[1]?.getD 0 ∈ keys := by
  have base : bits ms 0 = decode 28 r := congrArg (decode 28) root
  have admiss : eligible r (bits ms 1) = true := by
    apply decide_eq_true
    rw [← base]
    exact ⟨ok.sorted (show (0 : Fin 4) ≤ 1 by decide),ok.separate 0 1 (by decide)⟩
  have rel := List.all_eq_true.mp cov _ (covers ms ok 1)
  rw [admiss] at rel
  have val : (1 : Fin 4).val = (1 : Nat) := rfl
  have small : ms[1]?.getD 0 < 2^28 := ok.bounded 1
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem,bits,val,mask_decode small] using rel

end EFLK8Second
