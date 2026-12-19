module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddBank
public import EFL13.M33Three.ReciprocalTwoBatchMini57First
public import EFL13.M33Three.ReciprocalTwoBatchMini57Last
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
open Finset LL
open Tri (Rows)
open Stripe3 (Listed)
open Stripe3.Two (act)
open Stripe3.Two.Next (permutes permutes_ok)

def rescueBits (a b c : List ℕ) (s : ℕ) :=
  permutes roots s &&
  permit rescueWord rescueCells (act s a) 4 &&
  permit rescueWord rescueCells (act s b) 4 &&
  permit rescueWord rescueCells (act s c) 3

theorem rescued {A : Rows} (h : LongCase A) {a b c : List ℕ}
    (la : Listed (A 0) a) (lb : Listed (A 1) b) (lc : Listed (A 2) c)
    {s : ℕ} (ok : rescueBits a b c s = true) : Exception A := by
  simp only [rescueBits,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨pm,r⟩,s'⟩,t⟩ := ok
  obtain ⟨σ,move,transport⟩ := permutes_ok listed pm
  have nd : rescueCells.Nodup := by decide +kernel
  refine ⟨h,σ,move.nine,move.triples,?_⟩
  intro i
  rcases fourIdx i with rfl|rfl|rfl|rfl
  · exact (permitOK rescueSafe nd (transport la) (by rw [send_size,h.1];exact r)).1
  · exact (permitOK rescueSafe nd (transport lb) (by rw [send_size,h.2.1];exact s')).1
  · exact (permitOK rescueSafe nd (transport lc) (by rw [send_size,h.2.2.1];exact t)).1
  have empty : send σ (A 3) = ∅ := card_eq_zero.mp ((send_size σ (A 3)).trans h.2.2.2)
  rw [empty]
  simp [Fits]

def FourHoles (A : Rows) := LongCase A ∧ Listed (A 0) [34, 68, 136, 272] ∧ Listed (A 1) [36, 66, 144, 264] ∧
  (Listed (A 2) [12, 96, 384] ∨
    Listed (A 2) [20, 96, 384] ∨
    Listed (A 2) [10, 96, 384] ∨
    Listed (A 2) [18, 96, 384])

theorem fourRescued {A : Rows} (h : FourHoles A) : Exception A := by
  obtain ⟨g,a,b,c|c|c|c⟩ := h
  · exact rescued g a b c (s:=3582863168778768) (by decide +kernel)
  · exact rescued g a b c (s:=3582863451894288) (by decide +kernel)
  · exact rescued g a b c (s:=3582863451894288) (by decide +kernel)
  · exact rescued g a b c (s:=3582855398769168) (by decide +kernel)

theorem reduceFour (ordinary : ∀ n : ℕ, 7 ≤ n → n ≤ 11 → ∀ A : Rows, Standard n A →
    (∃ p ∈ bank, Applies A n p) ∨ FourHoles A) : TwoTail :=
  finish (fun n lo hi A s => (ordinary n lo hi A s).imp_right fourRescued)

def FirstRows (a : ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 11 → ∀ A : Rows, Standard n A → (A 0).card = a →
    ∀ x ∈ xs, Listed (A 0) x → (∃ p ∈ bank, Applies A n p) ∨ FourHoles A

theorem onHeads {n a : ℕ} (lo : 7 ≤ n) (hi : n ≤ 11) {A : Rows} (s : Standard n A)
    (size : (A 0).card = a) {xs : List (List ℕ)} (links : Reduces a xs)
    (rows : FirstRows a xs) : Nonempty (Plan firstNine root A) := by
  obtain ⟨σ,p,x,h,eq⟩ := links _ (s.matchings 0) (s.across 0) size
  apply restore p
  have std := s.move p.nine p.triples
  rcases rows n lo hi _ std ((send_size σ (A 0)).trans size) x h eq with ⟨_,_,u⟩|u
  · exact u.plan std
  exact (fourRescued u).plan

theorem byHeads (two : FirstRows 2 heads2) (three : FirstRows 3 heads3)
    (four : FirstRows 4 heads4) : TwoTail := by
  intro n lo hi A s
  have bound := card_le_card (s.matchings 0).subset
  rw [(s.matchings 0).card,show firstNine.card = 9 by decide +kernel] at bound
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  rcases (show (A 0).card = 2 ∨ (A 0).card = 3 ∨ (A 0).card = 4 by omega) with h|h|h
  · exact onHeads lo hi s h base2 two
  · exact onHeads lo hi s h base3 three
  exact onHeads lo hi s h base4 four
end EFL13M33Three.QuadNine.OddTwo.Small.Range
