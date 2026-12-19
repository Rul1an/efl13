module
public import EFL13.Rank5Local.K8SparseMove
public import EFL13.K8ReferenceExample
@[expose] public section
set_option linter.unusedSimpArgs false

namespace EFLK8Address
open EFLK8Packing EFLK8Transport EFLK8Reference
def digit (v i : Nat) := (v >>> (28*i)) % (2^28)
def unpack (v : Nat) := [digit v 0,digit v 1,digit v 2,digit v 3]
def defaultCode := 1 + (2 <<< 28) + (132 <<< 56) + (4204608 <<< 84)

theorem defaultColor : EFL13Completion.Colorable (family (unpack defaultCode)) := by
  have eq : unpack defaultCode = EFLK8ReferenceExample.dst := by decide +kernel
  exact eq.symm ▸ EFLK8ReferenceExample.target_colored

structure Shard where
  code : Nat → Nat
  valid : ∀ i, EFL13Completion.Colorable (family (unpack (code i)))

def checked (codes : Array Nat) (keys : List (List Nat)) (eq : codes.toList.map unpack = keys)
    (colors : ∀ ms ∈ keys, EFL13Completion.Colorable (family ms)) : Shard where
  code i := codes[i]?.getD defaultCode
  valid i := by
    cases h : codes[i]? with
    | none => simpa only [h,Option.getD_none] using defaultColor
    | some v =>
      simp only [h,Option.getD_some]
      apply colors
      rw [← eq]
      apply List.mem_map.mpr
      refine ⟨v,?_,rfl⟩
      exact List.mem_of_getElem? (by simpa using h)

def packedShard (n : Nat) (pos : 0 < n) (atCode : Nat → Nat) (keys : List (List Nat))
    (eq : List.ofFn (fun j : Fin n => unpack (atCode j.val)) = keys)
    (colors : ∀ ms ∈ keys, EFL13Completion.Colorable (family ms)) : Shard where
  code i := atCode (i%n)
  valid i := by
    apply colors
    rw [← eq,List.mem_ofFn]
    exact ⟨⟨i%n,Nat.mod_lt _ pos⟩,rfl⟩

def combine (shards : Array Shard) (i : Nat) : Nat :=
  match shards[i/512]? with
  | none => defaultCode
  | some s => s.code (i%512)

theorem combinedColor (shards : Array Shard) (i : Nat) :
    EFL13Completion.Colorable (family (unpack (combine shards i))) := by
  unfold combine
  split
  · exact defaultColor
  · exact Shard.valid _ _

end EFLK8Address
