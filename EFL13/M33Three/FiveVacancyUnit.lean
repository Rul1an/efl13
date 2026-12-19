module
public import EFL13.M33Three.FiveVacancyMask
public import EFL13.M33Three.FiveVacancyConflict

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLOuter8 EFLMask

def unitBook (s : List Nat) (u code x y : Nat) : Prop :=
  testBook s (fun _ => []) u code ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → shade code a = shade code b →
    (decode 8 a).card = 2 → (decode 8 b).card = 2 →
    (a = x ∧ b = y) ∨ (b = x ∧ a = y)

theorem unitBook.force {P : Block → Block → Prop} {s : List Nat} {u code x y : Nat}
    (book : unitBook s u code x y) (sym : ∀ ⦃a b⦄, P a b → P b a)
    (bad : BlocksAll (sys s) P) : P (decode 8 x) (decode 8 y) := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := book.1.sound
  simp only [empty] at ok
  obtain ⟨a,b,⟨ma,mb,ca,cb,ne,_,eq⟩,p⟩ := bad _ _ ok
  obtain ⟨v,hv,rfl⟩ := inSystem ma
  obtain ⟨w,hw,rfl⟩ := inSystem mb
  change shade code (mask (decode 8 v)) = shade code (mask (decode 8 w)) at eq
  rw [mask_decode (n:=8) (book.1.1 v hv),mask_decode (n:=8) (book.1.1 w hw)] at eq
  rcases book.2 v hv w hw (fun e => ne (congrArg (decode 8) e)) eq ca cb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact sym p

theorem twoBooks {s : List Nat} {u c d x y z : Nat}
    (a : unitBook s u c x y) (b : unitBook s u d x z)
    (ne : decode 8 y ≠ decode 8 z) (meet : ¬ Disjoint (decode 8 y) (decode 8 z)) :
    CoversRows (sys s) := by
  apply viaConflicts
  intro P sym rule bad
  exact rule _ _ _ ne meet ⟨a.force sym bad,b.force sym bad⟩

theorem oneBook {s : List Nat} {u c : Nat} (a : unitBook s u c 0 0) : CoversRows (sys s) := by
  intro R h
  by_contra no
  have bad := h.blocked no
  have ok := a.1.sound
  have empty : sys [] = ∅ := by simp [sys]
  simp only [empty] at ok
  obtain ⟨v,w,⟨mv,mw,cv,cw,ne,_,eq⟩,_⟩ := bad _ _ ok
  obtain ⟨x,hx,rfl⟩ := inSystem mv
  obtain ⟨y,hy,rfl⟩ := inSystem mw
  change shade c (mask (decode 8 x)) = shade c (mask (decode 8 y)) at eq
  rw [mask_decode (n:=8) (a.1.1 x hx),mask_decode (n:=8) (a.1.1 y hy)] at eq
  rcases a.2 x hx y hy (fun e => ne (congrArg (decode 8) e)) eq cv cw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne rfl
  · exact ne rfl

end EFL13M33Three.Vacancy
