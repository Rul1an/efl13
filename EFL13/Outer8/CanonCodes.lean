module
public import EFL13.Outer8.KeyOrbit
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours
theorem raw_owner {n : Nat × List Nat} (hn : n ∈ lowSpaces) (k : Nat → Digit) (g : LL.Space (keyFamily n.2 k)) :
    Owner (keyFamily n.2 k) n.2 k := by
  intro m hm
  have real := (raw_cases n.2 (bounded n hn) k _).mpr (.inr (.inl ⟨m,hm,rfl⟩))
  refine ⟨real,fun M mf eq => unique_fibre g mf real (sizes_named n hn m hm).1 ?_ ?_⟩
  · rw [eq]
  · rw [cut_lifted]

def canonicalCodes : List Nat → Nat → List Nat
  | [],_ => [0]
  | m::ms,k =>
    (if 3 ≤ (decode 8 m).card then [0] else List.range (min 6 (k+2))).flatMap (fun d =>
      (canonicalCodes ms (max k d)).map (fun n => d+6*n))
theorem canonical_contains (s : List Nat) (k : Nat → Digit) (top : Nat) (valid : Restricted top (s.map k))
    (fixed : ∀ m ∈ s, 3 ≤ (decode 8 m).card → k m = 0) : pack s k ∈ canonicalCodes s top := by
  induction s generalizing top with
  | nil => simp [pack,canonicalCodes]
  | cons m ms ih =>
    obtain ⟨next,tail⟩ := valid
    apply List.mem_flatMap.mpr
    refine ⟨(k m).val,?_,List.mem_map.mpr ⟨_,ih _ tail (fun n h => fixed n (List.mem_cons_of_mem _ h)),rfl⟩⟩
    split
    next big => simp [fixed m (List.mem_cons_self ..) big]
    next => apply List.mem_range.mpr;exact lt_min (k m).isLt (by omega)
end EFLOuter8
