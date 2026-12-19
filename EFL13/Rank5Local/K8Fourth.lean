module
public import EFL13.Rank5Local.K8Address
public import EFL13.Rank5Local.K8Third
@[expose] public section

namespace EFLK8Fourth
open Finset EFLK8Rows EFLK8Rows.Matchings EFLK8Transport EFLK8Reference EFLK8Sparse EFLK8Address EFLMask

/-- Each reference stores the sparse fourth matching, target address and two permutations. -/
def lastCode (z : Nat) := z % 2^20
def address (z : Nat) := (z >>> 20) % 2^16
def vertexCode (z : Nat) := (z >>> 36) % 2^24
def anchorCode (z : Nat) := (z >>> 60) % 256
def key (z : Nat) := word id 4 (lastCode z)
def original (a b c : Nat) := [word id 4 a,word id 4 b,word id 4 c]

def reads (a b c : Nat) (find : Nat → Nat) (z : Nat) : Bool :=
  let v := vertexCode z
  let s := anchorCode z
  let target := find (address z)
  let eq (i : Fin 4) code := word (quickEdge v) 4 code == digit target (anchorAt s i).val
  decide (Function.Injective (vertexAt v)) && decide (Function.Injective (anchorAt s)) &&
  eq 0 a && eq 1 b && eq 2 c && eq 3 (lastCode z)

private theorem component (w : Nat) (a : Fin 4) :
    (unpack w)[a.val]?.getD 0 = digit w a.val := by fin_cases a <;> rfl

theorem from_record {a b c z : Nat} {find : Nat → Nat} (h : reads a b c find z = true)
    (target : ∀ i, EFL13Completion.Colorable (EFLK8Packing.family (unpack (find i))))
    (ok : Admissible (original a b c ++ [key z])) :
    EFL13Completion.Colorable (EFLK8Packing.family (original a b c ++ [key z])) := by
  simp only [reads,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,ha⟩,h0⟩,h1⟩,h2⟩,h3⟩ := h
  apply reuse _ _ (vertexCode z) (anchorCode z) ok rfl hv ha _ (target (address z))
  change [moveWord _ (word id 4 a),moveWord _ (word id 4 b),moveWord _ (word id 4 c),
    moveWord _ (key z)] = [_,_,_,_]
  simp only [key,move_sparse _ hv,component,h0,h1,h2,h3]
  rfl

def gate (r s t : Nat) (b : Matching) : Bool :=
  let X := decode 28 r
  let Y := decode 28 s
  let Z := decode 28 t
  decide (Z.card ≤ b.card ∧ Disjoint X b ∧ Disjoint Y b ∧ Disjoint Z b ∧ 8 ≤ X.card+Y.card+Z.card+b.card)

def Complete (r s t : Nat) :=
  ∀ n, let ms := [r,s,t,n]
    Admissible ms → 8 ≤ (∑ i : Fin 4, (bits ms i).card) → EFL13Completion.Colorable (EFLK8Packing.family ms)

theorem close {keys : List Nat} (cov : catalogue.all (fun B => !gate r s t B || keys.contains (mask B)) = true)
    (every : ∀ n ∈ keys, Admissible [r,s,t,n] → EFL13Completion.Colorable (EFLK8Packing.family [r,s,t,n])) :
    Complete r s t := by
  intro n
  dsimp only
  intro ok total
  let ms := [r,s,t,n]
  let B := bits ms 3
  have eq : B = decode 28 n := rfl
  have elig : gate r s t B = true := by
    apply decide_eq_true
    rw [Fin.sum_univ_four] at total
    exact ⟨ok.sorted (show (2 : Fin 4) ≤ 3 by decide),ok.separate 0 3 (by decide),ok.separate 1 3 (by decide),
      ok.separate 2 3 (by decide),total⟩
  have hh := List.all_eq_true.mp cov B (covers ms ok 3)
  rw [elig] at hh
  have sm : n < 2^28 := ok.bounded 3
  apply every n _ ok
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem,eq,mask_decode sm] using hh

theorem block {zs : List Nat} (valid : zs.all (reads a b c find) = true)
    (target : ∀ i, EFL13Completion.Colorable (EFLK8Packing.family (unpack (find i))))
    (n : Nat) (hn : n ∈ zs.map key) (ok : Admissible (original a b c ++ [n])) :
    EFL13Completion.Colorable (EFLK8Packing.family (original a b c ++ [n])) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
  exact from_record (List.all_eq_true.mp valid _ hz) target ok

end EFLK8Fourth
