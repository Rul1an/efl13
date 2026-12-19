module
public import EFL13.M33Three.NineCount
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
abbrev Col := Nat × Nat
abbrev Deck := List Col

def basis (n : Nat) (d : Deck) :=
  d.all (fun r => (List.range n).all (fun i => decide (atRow r.2 i < 9)) &&
    d.all (fun t => if r.1 == t.1 then r.2 == t.2 else
      (r.1 &&& t.1 == 0) || (diff r.2 t.2 &&& stripe n == stripe n)))

def following (r : Col) (xs : Deck) :=
  xs.filter (fun t => decide (r.1 < t.1) && (r.1 &&& t.1 == 0))

def majority (n : Nat) (xs : Deck) :=
  xs.all (fun r => let ys := following r xs
    ys.all (fun t => (following t ys).all (fun u =>
      decide (n < 2 * ((good r.2 t.2 u.2 &&& stripe n) % 255)))))

structure Three (xs : Deck) (r t u : Col) : Prop where
  first : r ∈ xs
  next : t ∈ following r xs
  last : u ∈ following t (following r xs)

def Rainbow (i : Nat) (r t u : Col) :=
  atRow r.2 i ≠ atRow t.2 i ∧ atRow t.2 i ≠ atRow u.2 i ∧ atRow r.2 i ≠ atRow u.2 i

def Geometry (d : Deck) (i : Nat) :=
  (∀ r ∈ d, atRow r.2 i < 9) ∧
  (∀ r ∈ d, ∀ t ∈ d, r.1 = t.1 → r.2 = t.2) ∧
  ∀ r ∈ d, ∀ t ∈ d, r.1 ≠ t.1 → r.1 &&& t.1 ≠ 0 → atRow r.2 i ≠ atRow t.2 i

theorem lit {n i : Nat} (h : i < n) : (stripe n).testBit (8*i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    exact (lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp ih (fun e => by rw [e])

theorem geometry {n : Nat} {d : Deck} (ok : basis n d = true) (i : Nat) (hi : i < n) : Geometry d i := by
  have check (r) (hr : r ∈ d) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp (check r hr).1 _ (List.mem_range.mpr hi)),?_,?_⟩
  · intro r hr t ht same
    have h := List.all_eq_true.mp (check r hr).2 _ ht
    simpa [same] using h
  intro r hr t ht ne meet
  have h := List.all_eq_true.mp (check r hr).2 _ ht
  simp [ne,meet] at h
  apply diff_ne
  have e := congrArg (fun w : Nat => w.testBit (8*i)) h
  simpa only [Nat.testBit_and,lit hi,Bool.and_true] using e

theorem more {n : Nat} {xs : Deck} (bound : n < 255) (ok : majority n xs = true)
    {r t u : Col} (h : Three xs r t u) :
    n < 2 * (support (good r.2 t.2 u.2) n).card := by
  rw [← pop _ _ bound]
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok _ h.first) _ h.next) _ h.last)

theorem rainbow {n i : Nat} {r t u : Col} (h : i ∈ support (good r.2 t.2 u.2) n) :
    Rainbow i r t u := by
  have a := (mem_filter.mp h).2
  simp only [good,Nat.testBit_and,Bool.and_eq_true] at a
  exact ⟨diff_ne _ _ _ a.1.1,diff_ne _ _ _ a.1.2,diff_ne _ _ _ a.2⟩

def Joint (n : Nat) (d : Deck) := ∀ r t u x y z,
    Three (d.drop 6) r t u → Three (d.drop 6) x y z →
    ∃ i < n, Geometry d i ∧ Rainbow i r t u ∧ Rainbow i x y z

theorem joint {n : Nat} {d : Deck} (bound : n < 255) (base : basis n d = true)
    (ok : majority n (d.drop 6) = true) : Joint n d := by
  intro r t u x y z h j
  have a := more bound ok h
  have b := more bound ok j
  obtain ⟨i,hi,ji⟩ := common (range n) (support (good r.2 t.2 u.2) n)
    (support (good x.2 y.2 z.2) n) (filter_subset _ _) (filter_subset _ _)
    (by rwa [card_range]) (by rwa [card_range])
  have lt := mem_range.mp (mem_filter.mp hi).1
  exact ⟨i,lt,geometry base i lt,rainbow hi,rainbow ji⟩
end EFL13M33Three.NineSplit
