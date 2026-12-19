module
public import EFL13.SixQuad.Reps15
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Pi
@[expose] public section

/-!
# Gemeenschappelijke definities voor de normaalvorm van type (1,q)

De vijf is `F0 = {0,..,4}`. Het *geval* van twee quads `A, B` ten opzichte van een vijf `F` is een
getal 0..6 (7 = onmogelijk bij lineariteit), in de volgorde van `normaalvorm/schatting.py`:
`(max |A∩F|, min |A∩F|, |A∩B|, snijpunt op F)`.
-/

namespace EFLLeeg15
open Finset

def F0 : Line := ofMask 31

def caseKey (a b c : Nat) (on : Bool) : Nat :=
  if a = 0 ∧ b = 0 ∧ c = 0 then 0 else if a = 0 ∧ b = 0 ∧ c = 1 ∧ on = false then 1
  else if a = 1 ∧ b = 0 ∧ c = 0 then 2 else if a = 1 ∧ b = 0 ∧ c = 1 ∧ on = false then 3
  else if a = 1 ∧ b = 1 ∧ c = 0 then 4 else if a = 1 ∧ b = 1 ∧ c = 1 ∧ on = false then 5
  else if a = 1 ∧ b = 1 ∧ c = 1 ∧ on = true then 6 else 7

/-- Het geval van het paar quads `A, B` ten opzichte van de vijf `F`. -/
def geval (F A B : Line) : Nat :=
  caseKey (max (A ∩ F).card (B ∩ F).card) (min (A ∩ F).card (B ∩ F).card) (A ∩ B).card
    (decide ((A ∩ B).card = 1 ∧ A ∩ B ⊆ F))

/-- Toelaatbare extra quad bij genormaliseerde `F0, Q1, Q2` in geval `k`. -/
def condC (k : Nat) (Q1 Q2 t : Line) : Bool :=
  decide (t.card = 4 ∧ (t ∩ F0).card ≤ 1 ∧ (t ∩ Q1).card ≤ 1 ∧ (t ∩ Q2).card ≤ 1 ∧
    k ≤ geval F0 t Q1 ∧ k ≤ geval F0 t Q2)

/-- Drie extra quads zijn paarsgewijs lineair en geven geen kleiner geval. -/
def compat (k : Nat) (s : List Line) : Bool :=
  match s with
  | [a, b, c] => decide ((a ∩ b).card ≤ 1 ∧ (a ∩ c).card ≤ 1 ∧ (b ∩ c).card ≤ 1 ∧
      k ≤ geval F0 a b ∧ k ≤ geval F0 a c ∧ k ≤ geval F0 b c)
  | _ => false

/-- Een puntafbeelding uit een lijst. -/
def fl (f : List Nat) (i : P) : P := ⟨f.getD i.val 0 % 13, Nat.mod_lt _ (by decide)⟩

/-- Getuige: `f` is injectief en beeldt vertegenwoordiger `r` af op base plus aanvulling. -/
def witOK (bs : List Nat) (s : List Line) (w : Nat × List Nat) : Bool :=
  decide (Function.Injective (fl w.2)) &&
  decide ((sk (reps.getD w.1 [])).image (fun L => L.image (fl w.2)) = (bs.map ofMask).toFinset ∪ s.toFinset) &&
  decide (w.1 < 28)

/-- Twee lijsten paarsgewijs. -/
def allPairs {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: m => p a b && allPairs p l m
  | _, _ => false

theorem allPairs_mem {α β : Type} {p : α → β → Bool} :
    ∀ {l : List α} {m : List β}, allPairs p l m = true → ∀ a ∈ l, ∃ b ∈ m, p a b = true
  | [], [], _, a, ha => by simp at ha
  | a :: l, b :: m, h, x, hx => by
      simp only [allPairs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self .., h.1⟩
      · obtain ⟨c, hc, hp⟩ := allPairs_mem h.2 x hx
        exact ⟨c, List.mem_cons_of_mem _ hc, hp⟩
  | [], _ :: _, h, _, _ => by simp [allPairs] at h
  | _ :: _, [], h, _, _ => by simp [allPairs] at h

end EFLLeeg15
