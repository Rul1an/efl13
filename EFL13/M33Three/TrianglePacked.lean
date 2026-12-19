module
public import EFL13.M33Three.ExtraPaletteTriangle
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

def nibble (word i : Nat) := (word >>> (4*i)) &&& 15

def plan (base : List Nat) (size colours additions : Nat) : Plan :=
  ⟨base.zipIdx.map (fun v => (v.1, Fin.ofNat 13 (nibble colours v.2))),
    ((List.range size).map (nibble additions)).toArray⟩

structure Matrix where
  width : Nat
  rows : Array Nat

/-- Zero marks a geometrically impossible pair. Every other field stores one plus its palette mask. -/
def entry (m : Matrix) (i j : Nat) : Option Nat :=
  let v := (m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1)
  if v=0 then none else some (v-1)
def cell (xs : Array Nat) (ps : List Plan) (i j : Nat) : Option Nat :=
  if (line xs[i]! ∩ line xs[j]!).card ≤ 1 then some (pack (accepts xs i j) ps) else none

def triangleOK : Option Nat → Option Nat → Option Nat → Bool
  | some a, some b, some c => a &&& b &&& c != 0
  | _,_,_ => true

def checkRow (xs : Array Nat) (ps : List Plan) (m : Matrix) (i : Nat) :=
  (List.range xs.size).all (fun j => (entry m i j) == cell xs ps i j)

def checkTriangles (n : Nat) (m : Matrix) (i : Nat) :=
  (List.range n).all (fun j => (List.range n).all (fun k =>
    triangleOK (entry m i j) (entry m i k) (entry m j k)))

theorem solve_matrix {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (cov : potential core=xs.toList) (ok : ∀ p ∈ ps, valid core xs p=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (hits : ∀ i : Fin xs.size, checkTriangles xs.size m i=true) : ThreeSol core := by
  apply solve xs ps cov ok
  intro i j k ab ac bc
  have eq (a b : Fin xs.size) := beq_iff_eq.mp (List.all_eq_true.mp (rows a) _ (List.mem_range.mpr b.isLt))
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (hits i) _ (List.mem_range.mpr j.isLt)) _ (List.mem_range.mpr k.isLt)
  rw [eq i j,eq i k,eq j k] at tested
  simpa only [Hit,cell,ab,ac,bc,ite_true,triangleOK,bne_iff_ne] using tested
end EFL13M33Three.Triangle.Packed
