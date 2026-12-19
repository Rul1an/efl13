module
public import EFL13.Outer.OuterCore
@[expose] public section

namespace EFLOuter
def positions (m : ℕ) := (List.range 13).filter m.testBit

def imagePositions (sig : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (2 ^ digit sig i) ||| imagePositions sig rest

theorem bit_imagePositions (sig j : ℕ) (xs : List ℕ) :
    (imagePositions sig xs).testBit j = true ↔ ∃ i ∈ xs, digit sig i = j := by
  induction xs with
  | nil => simp [imagePositions]
  | cons i xs ih =>
    simp only [imagePositions, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    grind

theorem imagePositions_eq (sig m : ℕ) : imagePositions sig (positions m) = img sig m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_imagePositions, img, testBit_imgAux]
  simp [positions, and_assoc]

def fastLink (next : Tab) (slots : List (List ℕ)) (S link : ℕ) : Bool :=
  let sig := link % 2 ^ 52
  img sig 8191 == 8191 &&
    unpack 16 (next.get (link / 2 ^ 52)) == sortL (img sig S :: slots.map (imagePositions sig))

def fastParent (next : Tab) (len code : ℕ) (links : List ℕ) : Bool :=
  let rep := unpack 16 code
  zipOK (fastLink next (rep.map positions)) (gen rep 13 len 8191) links

theorem fastParent_eq (next : Tab) (len : ℕ) : fastParent next len = parentOK next len := by
  funext code links
  have h (rep : List ℕ) : fastLink next (rep.map positions) = linkOK next rep := by
    funext S link
    simp [fastLink, linkOK, List.map_map, Function.comp_def, imagePositions_eq]
  simp only [fastParent, parentOK, h]
end EFLOuter
