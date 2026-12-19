module
public import EFL13.M33Three.LeafTableSquare
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem opp {G : I4 → I4 → Prop} {F : I4 → Finset C} {a b c f : C}
    (h : Local G F) (size : ∀ i, 1 ≤ (F i).card)
    (p : G 0 2) (q : G 0 3) (r : G 1 2) (s : G 1 3)
    (m : ¬ G 0 1 → a ∈ pale) (n : ¬ G 2 3 → f ∈ pale)
    (sep : ¬ G 0 1 → ¬ G 2 3 → a ≠ f)
    (au : a ∉ F 0 ∪ F 1) (fv : f ∉ F 2 ∪ F 3)
    (bu : b ∉ (F 0 ∪ F 1) ∪ (F 2 ∪ F 3)) (cu : c ∉ (F 0 ∪ F 1) ∪ (F 2 ∪ F 3))
    (bc : b ≠ c) (ab : a ≠ b) (ac : a ≠ c) (fb : f ≠ b) (fc : f ≠ c) : Works G F pale := by
  have either (x y) (xy : x ≠ y) (missing : ¬ G x y) :
      ((x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∧ ¬ G 0 1) ∨
      ((x = 2 ∧ y = 3 ∨ x = 3 ∧ y = 2) ∧ ¬ G 2 3) := by
    have rev := mt (h.rev y x) missing
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
      simp at xy ⊢
    all_goals grind only
  simp only [mem_union,not_or] at au fv bu cu
  apply square (a:=a) (b:=b) (c:=c) (d:=c) (e:=b) (f:=f) h size
  · exact ⟨au.1,bu.1.1,cu.1.1,ab,ac,bc⟩
  · exact ⟨au.2,cu.1.2,bu.1.2,ac,ab,bc.symm⟩
  · exact ⟨bu.2.1,cu.2.1,fv.1,bc,fb.symm,fc.symm⟩
  · exact ⟨cu.2.2,bu.2.2,fv.2,bc.symm,fc.symm,fb.symm⟩
  · intro x y xy g
    rcases either x y xy g with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),k⟩|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),k⟩
    · exact m k
    · exact m k
    · exact n k
    · exact n k
  intro x y z w xy zw g j xz xw yz yw
  rcases either x y xy g with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),k⟩|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),k⟩ <;>
    rcases either z w zw j with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),l⟩|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),l⟩ <;>
    first | exact sep k l | exact (sep l k).symm | contradiction

end Table
end EFL13M33Three.Outside.Regular.Leaf
