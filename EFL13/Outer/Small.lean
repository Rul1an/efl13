module
public import Std
@[expose] public section
namespace EFLTable

def digit (sig i : Nat) : Nat := (sig >>> (4 * i)) % 16 % 13

def imgAux (sig m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => imgAux sig m n ||| (if m.testBit n = true then 2 ^ digit sig n else 0)

def img (sig m : Nat) : Nat := imgAux sig m 13

def adj : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, y => (if r.testBit y = true then r else 0) ||| adj rs y

def gen (rep : List Nat) : Nat → Nat → Nat → List Nat
  | _, 0, _ => [0]
  | 0, _ + 1, _ => []
  | n + 1, k + 1, avail =>
      (if k + 1 ≤ n then gen rep n (k + 1) avail else []) ++
      (if avail.testBit n = true then
        (gen rep n k (avail &&& (8191 ^^^ adj rep n))).map (· + 2 ^ n) else [])

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => if c = 0 then [] else c % 8192 :: unpack f (c / 8192)

inductive Tab where
  | leaf (code : Nat) (data : List Nat)
  | node (l r : Tab)

def Tab.get : Tab → Nat → Nat
  | .leaf c _, _ => c
  | .node l r, j => if j % 2 = 0 then l.get (j / 2) else r.get (j / 2)

def Tab.all (f : Nat → List Nat → Bool) : Tab → Bool
  | .leaf c d => f c d
  | .node l r => l.all f && r.all f

def zipOK (f : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipOK f as bs
  | _, _ => false

def lookup (m : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => if w / 16 = m then w % 16 else lookup m ws

def labN (labs j : Nat) : Fin 13 := ⟨digit labs j, Nat.mod_lt _ (by decide)⟩

def cenN (rows : List Nat) (r : Nat) : Fin 13 := ⟨lookup r rows % 13, Nat.mod_lt _ (by decide)⟩

def litOK (rep rows : List Nat) : Bool :=
  rep.all (fun r => rows.any fun w => w / 16 == r) &&
  (List.range 13).all (fun i => (List.range 13).all fun j => decide (i < j) →
      (rep.any fun r => r.testBit i && r.testBit j) || rows.any fun w => w / 16 == 2 ^ i + 2 ^ j) &&
  rows.all (fun a => rows.all fun b => a % 16 % 13 != b % 16 % 13 || a / 16 == b / 16 ||
      (a / 16 &&& b / 16) == 0)

def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

def sortL (l : List Nat) := l.foldr insertSorted []

def positions (m : Nat) := (List.range 13).filter m.testBit

def imagePositions (sig : Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => (2 ^ digit sig i) ||| imagePositions sig rest

def fastLink (next : Tab) (slots : List (List Nat)) (S link : Nat) : Bool :=
  let sig := link % 2 ^ 52
  img sig 8191 == 8191 &&
    unpack 16 (next.get (link / 2 ^ 52)) == sortL (img sig S :: slots.map (imagePositions sig))

def fastParent (next : Tab) (len code : Nat) (links : List Nat) : Bool :=
  let rep := unpack 16 code
  zipOK (fastLink next (rep.map positions)) (gen rep 13 len 8191) links

def inverseLabels (labs : Nat) : Nat :=
  (List.range 13).foldl (fun w i => w ||| (i <<< (4 * digit labs i))) 0

def quickClosed (labs inv : Nat) (rows : List Nat) (r : Nat) : Bool :=
  (positions r).all fun i =>
    let v := cenN rows r - labN labs i
    let j := digit inv v.val
    r.testBit j && decide (labN labs j = v)

def quickOwners (labs : Nat) (rows : List Nat) (r s : Nat) : Bool :=
  r == s || cenN rows r != cenN rows s ||
    (positions (r &&& s)).all fun i => decide (cenN rows r - labN labs i ≠ labN labs i)

def quickRefl (rep : List Nat) (labs : Nat) (rows : List Nat) : Bool :=
  img labs 8191 == 8191 && rep.all (quickClosed labs (inverseLabels labs) rows) &&
    rep.all (fun r => rep.all (quickOwners labs rows r))

def quickFinal (code : Nat) : List Nat → Bool
  | 0 :: labs :: rows => quickRefl (unpack 16 code) labs rows
  | 1 :: rows => litOK (unpack 16 code) rows
  | _ => false

def packedWords (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, bits => bits % (2^width) :: packedWords width n (bits >>> width)
end EFLTable
