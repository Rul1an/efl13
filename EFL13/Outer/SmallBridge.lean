module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.Small
public import EFL13.Outer.FastFinal
@[expose] public section

namespace EFLOuter
open EFL13Geometry

def ofSmall : EFLTable.Tab → Tab
  | .leaf c d => .leaf c d
  | .node l r => .node (ofSmall l) (ofSmall r)

theorem ofSmall_get (t : EFLTable.Tab) (j : ℕ) : (ofSmall t).get j = t.get j := by
  induction t generalizing j with
  | leaf => rfl
  | node l r hl hr => simp [ofSmall, Tab.get, EFLTable.Tab.get,hl,hr]

theorem ofSmall_all (t : EFLTable.Tab) (f : ℕ → List ℕ → Bool) :
    (ofSmall t).all f = t.all f := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp [ofSmall, Tab.all, EFLTable.Tab.all,hl,hr]

private theorem smallSort (l : List ℕ) : EFLTable.sortL l = sortL l := by
  have ins (a : ℕ) (xs : List ℕ) : EFLTable.insertSorted a xs = List.orderedInsert (· ≤ ·) a xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [EFLTable.insertSorted, List.orderedInsert,ih]
  simp [EFLTable.sortL,sortL,List.insertionSort,show EFLTable.insertSorted = List.orderedInsert (· ≤ ·) from funext (fun a => funext (ins a))]

private theorem img_eq : EFLTable.img = img := by
  funext sig m
  have aux (n) : EFLTable.imgAux sig m n = imgAux sig m n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [EFLTable.imgAux, imgAux, ih]; rfl
  exact aux 13

private theorem slots_eq : EFLTable.imagePositions = imagePositions := by
  funext sig xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [EFLTable.imagePositions, imagePositions, ih]; rfl

private theorem unpack_eq : EFLTable.unpack = unpack := by
  funext n c
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [EFLTable.unpack, unpack, ih]

private theorem adj_eq (rep : List ℕ) (n : ℕ) : EFLTable.adj rep n = adj rep n := by
  induction rep with
  | nil => rfl
  | cons r rs ih => simp only [EFLTable.adj, adj, ih]

private theorem gen_eq : EFLTable.gen = gen := by
  funext rep n k a
  induction n generalizing k a with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp only [EFLTable.gen,gen,ih,adj_eq]

private theorem zip_eq : EFLTable.zipOK = zipOK := by
  funext f xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> simp only [EFLTable.zipOK,zipOK,ih]

private theorem lookup_eq : EFLTable.lookup = lookup := by
  funext m xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [EFLTable.lookup, lookup,ih]

private theorem smallParent (t : EFLTable.Tab) (len : ℕ) :
    EFLTable.fastParent t len = fastParent (ofSmall t) len := by
  funext code links
  have step (slots : List (List ℕ)) (s link : ℕ) :
      EFLTable.fastLink t slots s link = fastLink (ofSmall t) slots s link := by
    simp only [EFLTable.fastLink,fastLink,ofSmall_get,smallSort,img_eq,unpack_eq,slots_eq]
  simp only [EFLTable.fastParent,fastParent,
    show EFLTable.fastLink t = fastLink (ofSmall t) from funext (fun slots => funext (fun s => funext (step slots s))),zip_eq,unpack_eq,gen_eq]
  rfl

private theorem smallFinal : EFLTable.quickFinal = quickFinal := by
  have center : EFLTable.cenN = cenN := by
    funext rows r
    simp only [EFLTable.cenN, cenN, lookup_eq]
  have closed : EFLTable.quickClosed = quickClosed := by
    funext labs inv rows r
    simp only [EFLTable.quickClosed,quickClosed,center]
    rfl
  have owners : EFLTable.quickOwners = quickOwners := by
    funext labs rows r s
    simp only [EFLTable.quickOwners,quickOwners,center]
    rfl
  funext c d
  match d with
  | 0 :: labs :: rows =>
    simp only [EFLTable.quickFinal, quickFinal, EFLTable.quickRefl, quickRefl, img_eq, unpack_eq,
      closed, owners]
    rfl
  | 1 :: rows => simp only [EFLTable.quickFinal,quickFinal,unpack_eq]; rfl
  | [] | [0] | (_+2) :: _ => rfl

theorem colour_of_small_catalogue (lens : List ℕ) (T : ℕ → EFLTable.Tab)
    (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ) (root : Tab.Mem 0 (ofSmall (T 0)))
    (levels : ∀ i (h : i < lens.length), (T i).all (EFLTable.fastParent (T (i+1)) lens[i]) = true)
    (final : (T lens.length).all EFLTable.quickFinal = true)
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) : EFL13Completion.Colorable Q := by
  apply colour_of_catalogue lens (fun i => ofSmall (T i)) hlen root ?_ ?_ Q size linear hcount
  · intro i hi
    rw [← fastParent_eq, ← smallParent, ofSmall_all]
    exact levels i hi
  · apply quickFinal_sound
    rw [ofSmall_all, ← smallFinal]
    exact final
end EFLOuter
