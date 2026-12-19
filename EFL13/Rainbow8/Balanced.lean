module
public import EFL13.Rainbow8.Normalize
@[expose] public section
namespace EFLRainbow8
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def balanced : Nat := 0xffffffffffffffffffffffeffff7fffffffffffffbfffffffddffff76fffffdfffffffffffffffffffffffffffffffdffeffffffffffdffffbfffeffffff7fdfffffffffbfffffeffffffffffffffffbfbfffffff7ffffffffffffffffffff3ffafffffffffffffff7f7fffffffff7ffffffdffdfffffeffeffffffcffffbfffffffbffffffdffffffffffffffffffffff9ffeffffffffffffdfffffffefffffffffffffffffeffffffff7fffffefffff7fffffbfffffffffffefffffffffff7effffffbff7fffdffefbfffff7b7fffffffffffffffffffffffffffff5ffffbfffbffdffeffffffffffffdffff7bffffbffffffffff7df7ffffffffffcfffffffffbff5fffdfffffbffffffff7fe7ff7bfff7fdbffedffffffffbfeffffffffffffffffffbffffffffffffffffffbffffdfbffffffffefffffffffffffffffdf7ffff7ffffffffffffdffffffffffffffffffbfffefffffffffdbfffffffffbffe7fffff95fffffbffdffffff7efffdbffdffffb7f7ffffffffeefbffffefffff7ffffeffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffdfff7ffffffbfffffdbffffeffb7ffffdbdf7ffffffbfff2fdbfffff5ffdfffffffb3ddf3ffffffbffffffffffffffffffffff
theorem fourCoverage : cover 3 tail1 balanced = true := by decide +kernel
private theorem inside : balanced &&& col0 = balanced := by decide +kernel
theorem live_of_balanced {r} (h : balanced.testBit r = true) : col0.testBit r = true := by
  have p := congrArg (fun n : Nat => n.testBit r) inside
  simpa [Nat.testBit_land,h] using p

def planeMatch (b : Bool) (p : Nat) := if b then p else col0 ^^^ p
def hueMask (s : Shade) (e : Nat) := planeMatch s.1 (table e).1 &&& planeMatch s.2.1 (table e).2.1 &&&
    planeMatch s.2.2 (table e).2.2
theorem mask_correct {r} (live : col0.testBit r = true) (s : Shade) (e : Nat) :
    (hueMask s e).testBit r = true ↔ edgeColor r e = s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [hueMask,planeMatch,edgeColor,shade,Nat.testBit_xor,live,Prod.ext_iff,and_assoc]

def threshold : List Nat → Nat → Nat
  | [],0 => col0
  | [],_+1 => 0
  | _::_,0 => col0
  | x::xs,k+1 => threshold xs (k+1) ||| (x &&& threshold xs k)
theorem threshold_sound (xs : List Nat) (k r : Nat) (h : (threshold xs k).testBit r = true) :
    k ≤ (xs.filter (fun m => m.testBit r)).length := by
  induction xs generalizing k with
  | nil => cases k <;> simp_all [threshold]
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [threshold,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true] at h
      by_cases on : x.testBit r = true
      · simp [on]
        rcases h with prev | ⟨_,prev⟩
        · have := ih (k+1) prev; omega
        · exact ih k prev
      · simp [on]
        exact ih (k+1) (h.resolve_right (fun hr => on hr.1))
private theorem checked (s : Shade) : balanced &&& threshold (edges.map (hueMask s)) 3 = balanced := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel
theorem three_each {r} (h : balanced.testBit r = true) (s : Shade) :
    3 ≤ (edges.filter (fun e => edgeColor r e = s)).length := by
  have p := congrArg (fun n : Nat => n.testBit r) (checked s)
  have th := threshold_sound (edges.map (hueMask s)) 3 r (by simpa [Nat.testBit_land,h] using p)
  have eq : (fun e => (hueMask s e).testBit r) = (fun e => decide (edgeColor r e = s)) := by
    funext e
    exact Bool.eq_iff_iff.mpr (by simpa using mask_correct (live_of_balanced h) s e)
  simpa [List.filter_map,Function.comp_def,eq] using th
end EFLRainbow8
