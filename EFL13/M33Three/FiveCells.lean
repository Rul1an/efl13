module
public import EFL13.M33Three.FiveRup

@[expose] public section
namespace EFL13M33Three.FiveBoard
open FiveRup

structure Shape where
  n : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def width (p : Shape) := 8 - p.n + p.d

def short (p : Shape) (x : Nat) : Bool :=
  if x < p.n then decide (x < p.a) else
  if x < 4 then decide (x < p.n + p.b) else
  if x < 8 - p.n then decide (x < 4 + p.c) else true

def mid (_p : Shape) (x : Nat) := decide (x < 4)
def long (p : Shape) (x : Nat) := decide (x < p.n ∨ 4 ≤ x ∧ x < 8 - p.n)
def num (p : Shape) (x : Nat) :=
  (short p x).toNat + (mid p x).toNat + (long p x).toNat

abbrev Cell := Nat × Nat
def cells (p : Shape) : List Cell :=
  let all := List.range (width p)
  ((all.filter (short p)).map (fun x => (0,x))) ++
  ((all.filter (mid p)).map (fun x => (1,x))) ++
  ((all.filter (long p)).map (fun x => (2,x)))

def idx (x i : Nat) := 4*x+i
def Colour (xs : List Cell) (v : Model) (r s : Nat) :=
  ∃ f : Cell → Nat, (∀ e ∈ xs, f e < 4 ∧ v (idx e.2 (f e)) = false ∧
    r.testBit (idx e.1 (f e)) = false ∧ s.testBit (idx e.2 (f e)) = false) ∧
    ∀ e ∈ xs, ∀ t ∈ xs, e ≠ t → (e.1 = t.1 ∨ e.2 = t.2) → f e ≠ f t

def paint (m : Nat) : List Cell → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | e::xs, w, r, s =>
    let a := idx e.1 (w % 4)
    let b := idx e.2 (w % 4)
    (m.testBit b && !r.testBit a && !s.testBit b) &&
      paint m xs (w / 4) (r ||| 2^a) (s ||| 2^b)

theorem clean {a b s : Nat} (h : (s ||| 2^a).testBit b = false) :
    s.testBit b = false ∧ a ≠ b := by
  simpa [Nat.testBit_or,Nat.testBit_two_pow] using h

theorem painted {v : Model} {m : Nat} {xs : List Cell} {w r s : Nat}
    (pass : paint m xs w r s = true) (no : ∀ j, m.testBit j = true → v j = false) :
    Colour xs v r s := by
  induction xs generalizing w r s with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons e xs ih =>
    simp only [paint,Bool.and_eq_true,Bool.not_eq_true'] at pass
    obtain ⟨f,hf,sep⟩ := ih pass.2
    let i := w % 4
    let g (t : Cell) := if t = e then i else f t
    have ge : g e = i := ite_eq_left rfl
    have away (t) (ht : t ∈ xs) (same : e.1 = t.1 ∨ e.2 = t.2) : i ≠ f t := by
      obtain ⟨_,_,a,b⟩ := hf t ht
      intro hit
      rcases same with x|x
      · exact (clean a).2 (by dsimp only [i] at hit;rw [x,hit])
      exact (clean b).2 (by dsimp only [i] at hit;rw [x,hit])
    refine ⟨g,?_,?_⟩
    · intro t h
      by_cases eq : t = e
      · subst t
        rw [ge]
        exact ⟨Nat.mod_lt _ (by decide),no _ pass.1.1.1,pass.1.1.2,pass.1.2⟩
      obtain ⟨a,b,c,d⟩ := hf t ((List.mem_cons.mp h).resolve_left eq)
      simp only [g, ite_eq_right eq]
      exact ⟨a,b,(clean c).1,(clean d).1⟩
    intro t ht u hu ne meet
    by_cases et : t = e
    · subst t
      simp only [g, ite_eq_left rfl, ite_eq_right ne.symm]
      exact away u ((List.mem_cons.mp hu).resolve_left ne.symm) meet
    have tin := (List.mem_cons.mp ht).resolve_left et
    by_cases eu : u = e
    · subst u
      simp only [g, ite_eq_left rfl, ite_eq_right et]
      exact (away t tin (meet.imp Eq.symm Eq.symm)).symm
    simp only [g, ite_eq_right et, ite_eq_right eu]
    exact sep t tin u ((List.mem_cons.mp hu).resolve_left eu) ne meet

end EFL13M33Three.FiveBoard
