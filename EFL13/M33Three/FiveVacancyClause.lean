module
public import EFL13.M33Three.FiveVacancyMask
public import EFL13.M33Three.FiveVacancyConflict

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLOuter8 EFLMask

abbrev Links := List (Nat × Nat)
def forces (P : Block → Block → Prop) : Links → Prop
  | [] => False
  | (x,y) :: cs => P (decode 8 x) (decode 8 y) ∨ forces P cs

theorem forces.of_mem {P : Block → Block → Prop} {a b : Nat} {cs : Links}
    (m : (a,b) ∈ cs) (p : P (decode 8 a) (decode 8 b)) : forces P cs := by
  induction cs with
  | nil => simp at m
  | cons v l ih =>
    obtain ⟨x,y⟩ := v
    rcases List.mem_cons.mp m with e|h
    · cases e
      rw [forces]; exact Or.inl p
    · rw [forces]; exact Or.inr (ih h)

def clauseBook (s : List Nat) (u code : Nat) (cs : Links) : Prop :=
  testBook s (fun _ => []) u code ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → shade code a = shade code b →
    (decode 8 a).card = 2 → (decode 8 b).card = 2 →
    (a,b) ∈ cs ∨ (b,a) ∈ cs

theorem clauseBook.force {P : Block → Block → Prop} {s : List Nat} {u code : Nat} {cs : Links}
    (book : clauseBook s u code cs) (sym : ∀ ⦃a b⦄, P a b → P b a)
    (bad : BlocksAll (sys s) P) : forces P cs := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := book.1.sound
  simp only [empty] at ok
  obtain ⟨a,b,⟨ma,mb,ca,cb,ne,_,eq⟩,p⟩ := bad _ _ ok
  obtain ⟨v,hv,rfl⟩ := inSystem ma
  obtain ⟨w,hw,rfl⟩ := inSystem mb
  change shade code (mask (decode 8 v)) = shade code (mask (decode 8 w)) at eq
  rw [mask_decode (n:=8) (book.1.1 v hv),mask_decode (n:=8) (book.1.1 w hw)] at eq
  rcases book.2 v hv w hw (fun e => ne (congrArg (decode 8) e)) eq ca cb with m|m
  · exact forces.of_mem m p
  · exact forces.of_mem m (sym p)

theorem collides {P : Block → Block → Prop} (rule : Reject P) {x y z : Nat}
    (a : P (decode 8 x) (decode 8 y)) (b : P (decode 8 x) (decode 8 z))
    (e : decode 8 y ≠ decode 8 z) (m : ¬ Disjoint (decode 8 y) (decode 8 z)) : False :=
  rule _ _ _ e m ⟨a,b⟩

end EFL13M33Three.Vacancy
