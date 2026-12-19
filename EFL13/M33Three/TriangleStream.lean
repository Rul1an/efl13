module
public import EFL13.M33Three.TriangleOrdered
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13M33Stars ExtraPalette Finset

def decodeField (v : Nat) := if v=0 then none else some (v-1)
def stream (width mask : Nat) (ab : Option Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, a, b => triangleOK ab (decodeField (a &&& mask)) (decodeField (b &&& mask)) &&
      stream width mask ab n (a >>> width) (b >>> width)

private theorem extractStream (w mask : Nat) (ab : Option Nat) (n i a b : Nat)
    (hi : i<n) (ok : stream w mask ab n a b=true) :
    triangleOK ab (decodeField ((a >>> (w*i)) &&& mask)) (decodeField ((b >>> (w*i)) &&& mask))=true := by
  induction n generalizing i a b with
  | zero => omega
  | succ n ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using first
    | succ i =>
      have h := ih i (a >>> w) (b >>> w) (by omega) tail
      simpa only [Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm (w*i) w] using h

def streamed (n : Nat) (m : Matrix) (i : Nat) :=
  let word := m.rows[i]!
  let mask := 2^m.width-1
  (List.range' i (n-i)).all (fun j =>
    let off := m.width*j
    let a := word >>> off
    let b := m.rows[j]! >>> off
    stream m.width mask (decodeField (a &&& mask)) (n-j) a b)

theorem ordered_of_stream {n : Nat} {m : Matrix} {i : Nat} (ok : streamed n m i=true) :
    orderedTriangles n m i=true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  have within := List.mem_range'_1.mp hk
  have pass := List.all_eq_true.mp ok j hj
  have le : j ≤ n := by omega
  have step := extractStream m.width (2^m.width-1) _ (n-j) (k-j) _ _ (by omega) pass
  have add : m.width*j+m.width*(k-j)=m.width*k := by rw [← Nat.mul_add]; congr 1; omega
  simpa only [entry,← Nat.shiftRight_add,add,decodeField] using step
end EFL13M33Three.Triangle.Packed
