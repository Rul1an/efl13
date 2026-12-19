module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section

namespace EFL13M33Three.Vacancy.Res
open EFLOuter8 EFLMask

/-- Two natural numbers encode the positive and negative literals separately. -/
def Clause (A : Nat → Prop) (p n : Nat) : Prop :=
  (∀ i, p.testBit i → ¬ A i) → (∀ i, n.testBit i → A i) → False

def clear (p k : Nat) := p ^^^ (p &&& 2^k)

theorem stays {p k i : Nat} (h : p.testBit i) (ne : k ≠ i) : (clear p k).testBit i := by
  simp [clear,h,ne]

theorem cut {A : Nat → Prop} {p n q m : Nat} (k : Nat)
    (a : Clause A p n) (b : Clause A q m) :
    Clause A (clear p k ||| q) (n ||| clear m k) := by
  intro hp hn
  by_cases hk : A k
  · apply b
    · exact fun i h => hp i (by simp [h])
    intro i h
    by_cases ne : k = i
    · exact ne ▸ hk
    exact hn i (by simp [stays h ne])
  · apply a
    · intro i h
      by_cases ne : k = i
      · exact ne ▸ hk
      exact hp i (by simp [stays h ne])
    exact fun i h => hn i (by simp [h])

theorem contradiction {A : Nat → Prop} (h : Clause A 0 0) : False :=
  h (by simp) (by simp)

theorem negative {A : Nat → Prop} (i j : Nat) (ne : ¬ (A i ∧ A j)) :
    Clause A 0 (2^i ||| 2^j) := by
  intro _ h
  exact ne ⟨h i (by simp [Nat.testBit_two_pow]),h j (by simp [Nat.testBit_two_pow])⟩

def digit (v i : Nat) : Block := decode 8 ((v >>> (8*i)) % 256)
def atom (P : Block → Block → Prop) (v w i : Nat) := P (digit v i) (digit w i)
def listed (p v w : Nat) (cs : Links) (is : List Nat) : Prop :=
  ∀ c ∈ cs, ∃ i ∈ is, p.testBit i ∧ ((v >>> (8*i)) % 256, (w >>> (8*i)) % 256) = c

theorem positive {P : Block → Block → Prop} {cs : Links} (v w p : Nat) (is : List Nat)
    (f : forces P cs) (ok : listed p v w cs is) : Clause (atom P v w) p 0 := by
  intro h _
  induction cs with
  | nil => exact f
  | cons c cs ih =>
    obtain ⟨x,y⟩ := c
    rw [forces] at f
    rcases f with t|t
    · obtain ⟨i,_,hi,e⟩ := ok _ (List.mem_cons_self ..)
      apply h i hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact t
    · exact ih t (fun z hz => ok z (List.mem_cons_of_mem _ hz))

theorem forbidPair {P : Block → Block → Prop} (v w i j : Nat)
    (sym : ∀ ⦃x y⦄, P x y → P y x) (no : Reject P)
    (a b : Bool) (x y z : Nat)
    (test : (if a then (digit w i,digit v i) else (digit v i,digit w i)) = (decode 8 x,decode 8 y) ∧
      (if b then (digit w j,digit v j) else (digit v j,digit w j)) = (decode 8 x,decode 8 z) ∧
      decode 8 y ≠ decode 8 z ∧ ¬ Disjoint (decode 8 y) (decode 8 z)) :
    Clause (atom P v w) 0 (2^i ||| 2^j) := by
  apply negative
  rintro ⟨hi,hj⟩
  apply no _ _ _ test.2.2.1 test.2.2.2
  have move (t : Bool) (l : Nat) (d : Block) (r : atom P v w l)
      (e : (if t then (digit w l,digit v l) else (digit v l,digit w l)) = (decode 8 x,d)) :
      P (decode 8 x) d := by
    cases t
    · obtain ⟨e1,e2⟩ := Prod.mk.inj e
      rw [← e1,← e2]
      exact r
    · obtain ⟨e1,e2⟩ := Prod.mk.inj e
      rw [← e1,← e2]
      exact sym r
  exact ⟨move a i _ hi test.1,move b j _ hj test.2.1⟩

end EFL13M33Three.Vacancy.Res
