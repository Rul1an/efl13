module
public import EFL13.Rank5Local.K8Reference
@[expose] public section

namespace EFLK8Sparse
open Finset EFLK8Transport EFLMask

namespace EflAux0361
def leftTable := 16228739186702991736438784
def rightTable := 19304294816645836863133905
def rankTable := 58065044851559257558563587499603869041033184899233412682816842834313703739861862950293887583232
end EflAux0361
open EflAux0361 (leftTable rightTable rankTable)
def endpoint (t : Nat) (i : Idx) : Fin 8 := Fin.ofNat 8 (t >>> (3*i.val))
def rank (a b : Fin 8) : Idx := Fin.ofNat 28 ((rankTable >>> (5*(8*a.val+b.val))) % 32)
private theorem tables : (∀ i, endpoint leftTable i = lo i ∧ endpoint rightTable i = hi i) ∧
    ∀ a b, a ≠ b → rank a b = indexOf a b := by decide +kernel

def quickEdge (p : Nat) (i : Idx) :=
  rank (vertexAt p (endpoint leftTable i)) (vertexAt p (endpoint rightTable i))

theorem quickEdge_eq (p : Nat) (inj : Function.Injective (vertexAt p)) (i : Idx) :
    quickEdge p i = edgeAt p i := by
  have ne : ∀ j : Idx, lo j ≠ hi j := by decide +kernel
  simp only [quickEdge,edgeAt,(tables.1 i).1,(tables.1 i).2,tables.2 _ _ (inj.ne (ne i))]

/-- At most four 5-bit slots. A nonzero slot denotes edge (slot minus one) modulo 28. -/
def word (g : Idx → Idx) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,b =>
    let k := b%32
    let tail := word g n (b >>> 5)
    if k=0 then tail else 2^(g (Fin.ofNat 28 (k-1))).val ||| tail

private theorem single (i : Idx) : decode 28 (2^i.val) = {i} := by
  ext j
  simp [decode,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

private theorem decode_or (a b : Nat) : decode 28 (a ||| b) = decode 28 a ∪ decode 28 b := by
  ext i
  simp [decode,Nat.testBit_or]

private theorem bounded (g : Idx → Idx) (n b : Nat) : word g n b < 2^28 := by
  induction n generalizing b with
  | zero => change 0 < 2^28; decide
  | succ n ih =>
    simp only [word]
    split
    · exact ih _
    · apply Nat.or_lt_two_pow _ (ih _)
      exact Nat.pow_lt_pow_right (by decide) (g _).isLt

private theorem decode_word (g : Idx → Idx) (n b : Nat) :
    decode 28 (word g n b) = (decode 28 (word id n b)).image g := by
  induction n generalizing b with
  | zero => simp [word,decode]
  | succ n ih =>
    simp only [word]
    split
    · exact ih _
    · simp only [decode_or,single,image_union,image_singleton,id_eq,ih]

theorem move_sparse (p : Nat) (inj : Function.Injective (vertexAt p)) (code : Nat) :
    moveWord p (word id 4 code) = word (quickEdge p) 4 code := by
  have eq : quickEdge p = edgeAt p := funext (quickEdge_eq p inj)
  rw [moveWord,← eq,← decode_word,mask_decode (bounded _ _ _)]

end EFLK8Sparse
