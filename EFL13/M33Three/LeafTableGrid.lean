module
public import EFL13.M33Three.LeafTableSeven
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

abbrev I4 := Fin 4
def quad {α : Type} (x y z u : α) (a : I4) :=
  if a = 0 then x else if a = 1 then y else if a = 2 then z else u
theorem index4 : ∀ i : I4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem twoLight (S : Finset C) (size : S.card ≤ 2) :
    ∃ a ∈ pale, ∃ b ∈ pale, a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  have large := le_card_sdiff (s:=S) (t:=pale)
  rw [show pale.card = 4 by decide] at large
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (show 2 ≤ (pale \ S).card by omega)
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp sz
  obtain ⟨i,u⟩ := mem_sdiff.mp (sub (show a ∈ ({a,b} : Finset C) by simp))
  obtain ⟨j,r⟩ := mem_sdiff.mp (sub (show b ∈ ({a,b} : Finset C) by simp))
  exact ⟨a,i,b,j,ab,u,r⟩

theorem grid (S R : Finset C) (s : S.card ≤ 2) (r : R.card ≤ 2) :
    ∃ a ∈ pale, ∃ b ∈ pale, ∃ e ∈ pale, ∃ f ∈ pale,
      a ≠ b ∧ e ≠ f ∧ a ≠ e ∧ b ≠ f ∧ a ∉ S ∧ b ∉ S ∧ e ∉ R ∧ f ∉ R := by
  obtain ⟨a,ma,b,mb,ab,u,w⟩ := twoLight S s
  obtain ⟨e,me,f,mf,ef,v,l⟩ := twoLight R r
  by_cases g : a = e ∨ b = f
  · exact ⟨a,ma,b,mb,f,mf,e,me,ab,ef.symm,by grind,by grind,u,w,l,v⟩
  exact ⟨a,ma,b,mb,e,me,f,mf,ab,ef,fun h => g (.inl h),fun h => g (.inr h),u,w,v,l⟩

def gridB (a b e f : C) : I4 → I4 → Option C :=
  quad (quad none (some 4) (some a) (some e))
       (quad (some 4) none (some b) (some f))
       (quad (some a) (some b) none none)
       (quad (some e) (some f) none none)

def gridW (a b e f : C) : I4 → Finset C :=
  quad ((pale.erase a).erase e) ((pale.erase b).erase f) ∅ ∅

theorem not4 {j : C} (m : j ∈ pale) : j ≠ 4 := by
  rintro rfl
  exact (by decide : (4 : C) ∉ pale) m

end Table
end EFL13M33Three.Outside.Regular.Leaf
