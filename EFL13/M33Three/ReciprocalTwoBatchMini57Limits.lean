module
public import EFL13.M33Three.ReciprocalTwoBatchMini57First
public import EFL13.M33Three.ReciprocalTwoBatchMini57Last
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open Stripe3 (Listed)
open Stripe3.Two.Next (permutes)
open EFL13Geometry (Family)
open Tri (Rows)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def waste (P : Vote → Bool) (V : Deck) := (V.filter (fun v => !P v)).length

theorem win {P Q R : Vote → Bool} {V : Deck}
    (h : waste P V + waste Q V + waste R V < V.length) :
    ∃ v ∈ V, P v = true ∧ Q v = true ∧ R v = true := by
  induction V with
  | nil => simp [waste] at h
  | cons v V ih =>
    by_cases ok : P v = true ∧ Q v = true ∧ R v = true
    · exact ⟨v,List.mem_cons_self,ok⟩
    have low : waste P V + waste Q V + waste R V < V.length := by
      cases p : P v <;> cases q : Q v <;> cases r : R v <;>
        simp [p,q,r,waste] at ok h ⊢ <;> omega
    obtain ⟨u,m,t⟩ := ih low
    exact ⟨u,List.mem_cons_of_mem _ m,t⟩

structure Band where
  vs : Deck
  b : ℕ
  c : ℕ
  d : ℕ

def limit (B : Band) : ℕ → ℕ
  | 0 => 0
  | 1 => B.b
  | 2 => B.c
  | _ => B.d

def ready (x : List ℕ) (n : ℕ) (B : Band) : Bool :=
  (B.vs.all fun v => permutes roots v.2 && vote v x n) &&
  (n != 2 || decide (2*B.c < B.vs.length ∧ B.c + 2*B.b < B.vs.length)) &&
  (n != 3 || decide (B.d < B.vs.length ∧ B.c + B.b < B.vs.length ∧ 3*B.b < B.vs.length)) &&
  (n != 4 || decide (B.c < B.vs.length ∧ 2*B.b < B.vs.length))

def admitted (r : List ℕ) (n : ℕ) (B : Band) : Bool :=
  decide (waste (fun v => vote v r n) B.vs ≤ limit B n)

theorem roomOK {x : List ℕ} {a b c d : ℕ} {B : Band}
    (h : ready x a B = true) (top : a ≤ 4) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (mass : a + b + c + d = 6) : limit B b + limit B c + limit B d < B.vs.length := by
  simp only [ready,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  have shape :
      (a = 4 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨ (a = 4 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
      (a = 3 ∧ b = 3 ∧ c = 0 ∧ d = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨
      (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 0) ∨
      (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 1) := by
    have aa : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have bb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases aa with u|u|u <;> rcases bb with v|v|v <;> omega
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [limit] <;> omega

abbrev Trio := Band × Band × Band
def abundant (t : Trio) (n : ℕ) (r : List ℕ) :=
  let p := admitted r n t.1
  let q := admitted r n t.2.1
  let s := admitted r n t.2.2
  (p && q || p && s || q && s) && (n == 2 || (p && q && s))

def tests (x : List ℕ) (n : ℕ) (t : Trio) : Bool :=
  ready x n t.1 && ready x n t.2.1 && ready x n t.2.2 &&
  (List.range (min n (6-n)+1)).all fun j => (matching j).all (abundant t j)

theorem selectBand {t : Trio} {x : List ℕ} {a b c d : ℕ}
    (h : tests x a t = true) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (mass : a+b+c+d = 6) {r s u : List ℕ}
    (mr : r ∈ matching b) (ms : s ∈ matching c) (mu : u ∈ matching d) :
    ∃ B, ready x a B = true ∧ admitted r b B = true ∧ admitted s c B = true ∧
      admitted u d B = true := by
  simp only [tests,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have i := h.2 b (by omega) r mr
  have j := h.2 c (by omega) s ms
  have k := h.2 d (by omega) u mu
  have ne : d ≠ 2 := by omega
  simp only [abundant,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at i j k
  obtain ⟨⟨p,q⟩,z⟩ := k.2.resolve_left ne
  rcases i.1 with (⟨a1,a2⟩|⟨a1,a3⟩)|⟨a2,a3⟩ <;>
    rcases j.1 with (⟨b1,b2⟩|⟨b1,b3⟩)|⟨b2,b3⟩ <;>
    first
    | exact ⟨_,h.1.1.1,a1,b1,p⟩
    | exact ⟨_,h.1.1.2,a2,b2,q⟩
    | exact ⟨_,h.1.2,a3,b3,z⟩

theorem play {A : Rows} (s : Standard 6 A) {x : List ℕ}
    (head : Listed (A 0) x) {t : Trio} (pass : tests x (A 0).card t = true)
    (top : (A 0).card ≤ 4) : Nonempty (Plan firstNine root A) := by
  obtain ⟨r,mr,lr,_⟩ := located (s.matchings 1) (s.across 1) rfl
  obtain ⟨u,mu,lu,_⟩ := located (s.matchings 2) (s.across 2) rfl
  obtain ⟨y,my,ly,_⟩ := located (s.matchings 3) (s.across 3) rfl
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  obtain ⟨B,h,a,b,c⟩ := selectBand pass ab bc cd s.mass mr mu my
  have room := roomOK h top ab bc cd s.mass
  simp only [admitted,decide_eq_true_eq] at a b c
  obtain ⟨v,m,v1,v2,v3⟩ := win (lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add a b) c) room)
  simp only [ready,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨valid,v0⟩ := h.1.1.1 v m
  have labels : Named A ![x,r,u,y] := by
    intro j
    rcases fourIdx j with rfl|rfl|rfl|rfl
    · exact head
    · exact lr
    · exact lu
    exact ly
  refine applyVote s labels valid ?_
  intro j
  rcases fourIdx j with rfl|rfl|rfl|rfl
  · exact v0
  · exact v1
  · exact v2
  exact v3

def Supply (n : ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ x ∈ xs, ∃ t, tests x n t = true

theorem dispatch {A : Rows} (s : Standard 6 A) (top : (A 0).card ≤ 4)
    {n : ℕ} (size : (A 0).card = n) {xs : List (List ℕ)}
    (cover : Reduces n xs) (supply : Supply n xs) : Nonempty (Plan firstNine root A) := by
  obtain ⟨σ,p,x,m,rep⟩ := cover _ (s.matchings 0) (s.across 0) size
  obtain ⟨t,h⟩ := supply _ m
  apply restore p
  apply play (s.move p.nine p.triples) rep (t:=t)
  · rw [send_size,size];exact h
  rw [send_size];exact top

theorem cover57 (a : Supply 2 heads2) (b : Supply 3 heads3) (c : Supply 4 heads4) :
    Cover 6 := by
  intro A s
  have bound := card_le_card (s.matchings 0).subset
  rw [(s.matchings 0).card,show firstNine.card = 9 by decide +kernel] at bound
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  have top : (A 0).card ≤ 4 := by omega
  rcases (show (A 0).card = 2 ∨ (A 0).card = 3 ∨ (A 0).card = 4 by omega) with h|h|h
  · exact dispatch s top h base2 a
  · exact dispatch s top h base3 b
  exact dispatch s top h base4 c
end EFL13M33Three.QuadNine.OddTwo.Small
