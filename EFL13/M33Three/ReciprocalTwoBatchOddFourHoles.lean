module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFourRoute
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.FourRoute.Last
open Stripe3.Two.Next (permutes)

/-- For Fast4.fits this is the conclusion of Fast4.slabOK. -/
def Rect (P : Bet → Word → Prop) (a : Word) (xs ys zs : List Word) : Prop :=
  ∀ b ∈ xs, ∀ c ∈ ys, ∀ d ∈ zs,
    (∃ v : Bet, permutes roots v.2 = true ∧ P v a ∧ P v b ∧ P v c ∧ P v d) ∨
      holes a b c d = true

/-- Only one value of the first axis admits exceptions. Every omitted cell
    on the second axis has to pass the original holes predicate. -/
theorem splitRow {P : Bet → Word → Prop} {a bs cs ds : Word}
    (b₀ : Word) (exceptional : List Word)
    (core : Rect P a ((rows a bs).filter (fun b => b != b₀)) (rows a cs) (rows a ds))
    (side : Rect P a [b₀] ((rows a cs).filter (fun c => !exceptional.contains c)) (rows a ds))
    (check : exceptional.all (fun c => (rows a ds).all (holes a b₀ c)) = true) :
    Table P a bs cs ds := by
  intro b hb c hc d hd
  by_cases same : b = b₀
  · subst b
    by_cases keep : exceptional.contains c = true
    · have h := List.all_eq_true.mp check c (List.contains_iff_mem.mp keep)
      exact .inr (List.all_eq_true.mp h d hd)
    exact side b₀ List.mem_cons_self c
      (List.mem_filter.mpr ⟨hc,by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using keep⟩) d hd
  exact core b (List.mem_filter.mpr ⟨hb,bne_iff_ne.mpr same⟩) c hc d hd

/-- These words follow the order of matching, without sorting the two axes. -/
def head : Word := [34,68,136,272]
def special : Word := [66,36,264,144]
def allowed : List Word := [[10,96,384],[12,96,384],[18,96,384],[20,96,384]]

def X := (rows head [4]).filter (fun b => b != special)
def Y := rows head [3]
def Z := rows head [0]
def rest := Y.filter (fun c => !allowed.contains c)

theorem checkAllowed : allowed.all (fun c => Z.all (holes head special c)) = true := by
  decide +kernel

theorem join {P : Bet → Word → Prop} (core : Rect P head X Y Z)
    (side : Rect P head [special] rest Z) : Table P head [4] [3] [0] :=
  splitRow (P:=P) (a:=head) (bs:=[4]) (cs:=[3]) (ds:=[0])
    special allowed core side checkAllowed

end EFL13M33Three.QuadNine.OddTwo.Small.Range.FourRoute.Last
