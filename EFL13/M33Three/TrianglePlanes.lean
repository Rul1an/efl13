module
public import EFL13.M33Three.TriangleOrdered
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

structure Planes where
  live : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
deriving BEq, DecidableEq, Inhabited

def planes (ps : List Plan) (i : Nat) : Planes :=
  ⟨pack (fun p => decide (chosen p i<13)) ps,
   pack (fun p => (chosen p i).testBit 0) ps, pack (fun p => (chosen p i).testBit 1) ps,
   pack (fun p => (chosen p i).testBit 2) ps, pack (fun p => (chosen p i).testBit 3) ps⟩

private theorem packAt {α : Type} (f : α → Bool) (ps : List α) (i : Nat) :
    (pack f ps).testBit i = ((ps[i]?).map f).getD false := by
  induction ps generalizing i with
  | nil => simp [pack]
  | cons p tail ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (ih i)

def available (a b : Planes) (disjoint : Bool) :=
  let v := a.live &&& b.live
  if disjoint then v else v &&& ((a.c0 ^^^ b.c0) ||| (a.c1 ^^^ b.c1) |||
    (a.c2 ^^^ b.c2) ||| (a.c3 ^^^ b.c3))

private theorem nibble_diff : ∀ a b : Fin 13, (a.val != b.val) =
    ((a.val.testBit 0 ^^ b.val.testBit 0) || (a.val.testBit 1 ^^ b.val.testBit 1) ||
    (a.val.testBit 2 ^^ b.val.testBit 2) || (a.val.testBit 3 ^^ b.val.testBit 3)) := by decide +kernel

theorem available_eq (xs : Array Nat) (ps : List Plan) (i j : Nat) :
    available (planes ps i) (planes ps j) (xs[i]! &&& xs[j]! == 0) = pack (accepts xs i j) ps := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases dis : xs[i]! &&& xs[j]! = 0
  · cases h : ps[b]? <;> simp [available,planes,packAt,Nat.testBit_and,accepts,dis,h]
  · have off : (xs[i]! &&& xs[j]! == 0) = false := by simpa using dis
    cases h : ps[b]? with
    | none => simp [available,planes,packAt,Nat.testBit_and,off,h]
    | some p =>
      by_cases ai : chosen p i<13
      · by_cases aj : chosen p j<13
        · have d := nibble_diff ⟨_,ai⟩ ⟨_,aj⟩
          simpa [available,planes,packAt,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,accepts,off,h,ai,aj] using d.symm
        · simp [available,planes,packAt,Nat.testBit_and,accepts,off,h,ai,aj]
      · simp [available,planes,packAt,Nat.testBit_and,accepts,off,h,ai]

def fastCell (xs : Array Nat) (cols : Array Planes) (i j : Nat) : Option Nat :=
  if (line xs[i]! ∩ line xs[j]!).card≤1 then
    some (available cols[i]! cols[j]! (xs[i]! &&& xs[j]! == 0)) else none

def fastRow (xs : Array Nat) (cols : Array Planes) (m : Matrix) (i : Nat) :=
  (List.range xs.size).all (fun j => entry m i j == fastCell xs cols i j)

theorem row_of_planes {xs : Array Nat} {ps : List Plan} {cols : Array Planes} {m : Matrix}
    (exactCols : ∀ i : Fin xs.size, cols[i.val]! = planes ps i)
    (i : Fin xs.size) (ok : fastRow xs cols m i=true) : checkRow xs ps m i=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have eq := List.all_eq_true.mp ok _ hj
  have e := exactCols ⟨j,List.mem_range.mp hj⟩
  change cols[j]! = planes ps j at e
  simpa only [fastCell,cell,e,exactCols i,available_eq] using eq
end EFL13M33Three.Triangle.Packed
