module
public import EFL13.M33Three.LeafTableJobReplace
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

theorem clawTwo {G : I4 → I4 → Prop} {F : I4 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quad 1 1 1 2 i)
    (n : ¬ G 0 1) (m : ¬ G 0 2) (p : G 0 3) (q : G 1 3) (r : G 2 3) :
    Works G F pale := by
  obtain ⟨a,b,d,ab,ad,bd,ma,mb,md,na,nb,nd⟩ := threePale (F 0) (sz 0)
  let V : Finset C := {a,b,d}
  have sa : V.card = 3 := card_eq_three.mpr ⟨a,b,d,ab,ad,bd,rfl⟩
  have dis : Disjoint V (F 0) := by
    simp [V,disjoint_insert_left,disjoint_singleton_left,na,nb,nd]
  obtain ⟨g,inj,free,diff⟩ := replaceThree V (F 0) (F 3) sa (sz 0) (sz 3) dis
  have aa : a ∈ V := by simp [V]
  have bb : b ∈ V := by simp [V]
  have dd : d ∈ V := by simp [V]
  have full (x : I4) (ne : x ≠ 3) : G x 3 := by
    rcases index4 x with rfl|rfl|rfl|rfl
    · exact p
    · exact q
    · exact r
    contradiction
  have ends (i j) (ij : i ≠ j) (no : ¬ G i j) : i ≠ 3 ∧ j ≠ 3 := by
    constructor
    · rintro rfl
      exact no (h.rev _ _ (full _ ij.symm))
    rintro rfl
    exact no (full _ ij)
  have twin (i : I4) (s : (F i).card = 1) (ne : 0 ≠ i) (no : ¬ G 0 i) : F i = F 0 := by
    obtain ⟨t,u,v⟩ := h.share _ _ ne no
    obtain ⟨x,e⟩ := card_eq_one.mp (show (F 0).card = 1 from sz 0)
    obtain ⟨y,l⟩ := card_eq_one.mp s
    rw [e,mem_singleton] at u
    rw [l,mem_singleton] at v
    rw [l,e,← u,← v]
  have low (i) : 1 ≤ (F i).card := by rw [sz]; unfold quad; split_ifs <;> decide
  apply square (a:=a) (b:=b) (c:=g d) (d:=d) (e:=g b) (f:=g a) h low
  · exact ⟨na,nb,(free d dd).1,ab,(diff d dd a aa ad.symm).symm,(diff d dd b bb bd.symm).symm⟩
  · rw [twin 1 (sz 1) (by decide) n]
    exact ⟨na,nd,(free b bb).1,ad,(diff b bb a aa ab.symm).symm,(diff b bb d dd bd).symm⟩
  · rw [twin 2 (sz 2) (by decide) m]
    exact ⟨nb,nd,(free a aa).1,bd,(diff a aa b bb ab).symm,(diff a aa d dd ad).symm⟩
  · exact ⟨(free d dd).2,(free b bb).2,(free a aa).2,
      fun e => bd (inj bb dd e.symm),fun e => ad (inj aa dd e.symm),fun e => ab (inj aa bb e.symm)⟩
  · intro x y xy no
    obtain ⟨u,v⟩ := ends x y xy no
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
      first | contradiction | exact ma | exact mb | exact md
  intro x y l w xy lw u v xz xw yz yw
  obtain ⟨i,j⟩ := ends x y xy u
  obtain ⟨k,s⟩ := ends l w lw v
  exact (overlap3 x y l w i j k s xy lw xz xw yz yw).elim

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
