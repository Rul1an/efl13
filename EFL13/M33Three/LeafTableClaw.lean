module
public import EFL13.M33Three.LeafTableCycle
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem threePale (S : Finset C) (one : S.card = 1) :
    ∃ a b d : C, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ∈ pale ∧ b ∈ pale ∧ d ∈ pale ∧
      a ∉ S ∧ b ∉ S ∧ d ∉ S := by
  have large := le_card_sdiff (s:=S) (t:=pale)
  rw [show pale.card = 4 by decide] at large
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ (pale \ S).card by omega)
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp sz
  obtain ⟨i,u⟩ := mem_sdiff.mp (sub (show a ∈ ({a,b,d} : Finset C) by simp))
  obtain ⟨j,r⟩ := mem_sdiff.mp (sub (show b ∈ ({a,b,d} : Finset C) by simp))
  obtain ⟨k,v⟩ := mem_sdiff.mp (sub (show d ∈ ({a,b,d} : Finset C) by simp))
  exact ⟨a,b,d,ab,ad,bd,i,j,k,u,r,v⟩

theorem overlap3 : ∀ x y z w : I4, x ≠ 3 → y ≠ 3 → z ≠ 3 → w ≠ 3 → x ≠ y → z ≠ w →
    x ≠ z → x ≠ w → y ≠ z → y ≠ w → False := by decide

theorem claw {G : I4 → I4 → Prop} {F : I4 → Finset C}
    (h : Local G F) (size : ∀ i, (F i).card = 1)
    (n : ¬ G 0 1) (m : ¬ G 0 2) (full : ∀ x, x ≠ 3 → G x 3) : Works G F pale := by
  obtain ⟨a,b,d,ab,ad,bd,ma,mb,md,na,nb,nd⟩ := threePale _ (size 0)
  let A : Finset C := {a,b,d}
  have sa : A.card = 3 := card_eq_three.mpr ⟨a,b,d,ab,ad,bd,rfl⟩
  have bound : (A ∪ F 0 ∪ F 3).card < (univ : Finset C).card := by
    have := card_union_le A (F 0)
    have := card_union_le (A ∪ F 0) (F 3)
    rw [card_univ,Fintype.card_fin]
    have := size 0
    have := size 3
    omega
  obtain ⟨t,_,nt⟩ := exists_mem_notMem_of_card_lt_card bound
  simp only [mem_union,not_or] at nt
  obtain ⟨z,ez⟩ := card_eq_one.mp (size 3)
  let g := fun i : C => if i = z then t else i
  have fresh (i : C) : g i ∉ F 3 := by
    by_cases hz : i = z
    · simpa [g,hz] using nt.2
    simp [g,hz,ez]
  have allowed (i : C) (k : i ∉ F 0) : g i ∉ F 0 := by
    unfold g
    split
    · exact nt.1.2
    exact k
  have neq (i j : C) (ji : i ≠ j) (mj : j ∈ A) : g i ≠ j := by
    unfold g
    split
    · exact fun eq => nt.1.1 (eq.symm ▸ mj)
    exact ji
  have diff (i j : C) (ji : i ≠ j) (mi : i ∈ A) (mj : j ∈ A) : g i ≠ g j := by
    by_cases iz : i = z
    · rw [show g j = j from ite_eq_right (by grind)]
      exact neq i j ji mj
    rw [show g i = i from ite_eq_right iz]
    exact (neq j i ji.symm mi).symm
  have aa : a ∈ A := by simp [A]
  have bb : b ∈ A := by simp [A]
  have dd : d ∈ A := by simp [A]
  have ends (i j) (ij : i ≠ j) (no : ¬ G i j) : i ≠ 3 ∧ j ≠ 3 := by
    constructor
    · rintro rfl
      exact no (h.rev _ _ (full _ ij.symm))
    rintro rfl
    exact no (full _ ij)
  apply square (a:=a) (b:=b) (c:=g d) (d:=d) (e:=g b) (f:=g a) h (fun i => (size i).ge)
  · exact ⟨na,nb,allowed _ nd,ab,(neq d a ad.symm aa).symm,(neq d b bd.symm bb).symm⟩
  · rw [← twins h size (by decide) n]
    exact ⟨na,nd,allowed _ nb,ad,(neq b a ab.symm aa).symm,(neq b d bd dd).symm⟩
  · rw [← twins h size (by decide) m]
    exact ⟨nb,nd,allowed _ na,bd,(neq a b ab bb).symm,(neq a d ad dd).symm⟩
  · exact ⟨fresh _,fresh _,fresh _,diff d b bd.symm dd bb,diff d a ad.symm dd aa,diff b a ab.symm bb aa⟩
  · intro x y xy no
    obtain ⟨u,v⟩ := ends x y xy no
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
      first | contradiction | exact ma | exact mb | exact md
  intro x y l w xy lw r s xz xw yz yw
  obtain ⟨u,v⟩ := ends x y xy r
  obtain ⟨k,j⟩ := ends l w lw s
  exact (overlap3 x y l w u v k j xy lw xz xw yz yw).elim

end Table
end EFL13M33Three.Outside.Regular.Leaf
