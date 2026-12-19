module
public import EFL13.M33Three.QuadNineRename
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Cells
abbrev left3 : Line := {0,1,2}
abbrev right3 : Line := {0,3,4}
abbrev types3 : Finset Line := {{0,5,6},{1,3,5},{1,5,6},{5,6,7}}
abbrev model (G : Line) : Finset Line := {left3,right3,G}

theorem fourTypes (a b c : Nat) (ba : b ≤ a) (a1 : a ≤ 1) (cb : c ≤ b) :
    ∃ G ∈ types3, (left3 ∩ G).card = a ∧ (right3 ∩ G).card = b ∧
      (left3 ∩ right3 ∩ G).card = c := by
  by_cases z : c = 1
  · have aa : a = 1 := by omega
    have bb : b = 1 := by omega
    subst a b c
    exact ⟨{0,5,6}, by decide +kernel⟩
  have cz : c = 0 := by omega
  subst c
  by_cases y : b = 1
  · have aa : a = 1 := by omega
    subst a b
    exact ⟨{1,3,5}, by decide +kernel⟩
  have bz : b = 0 := by omega
  subst b
  rcases (show a = 1 ∨ a = 0 from by omega) with rfl|rfl
  · exact ⟨{1,5,6}, by decide +kernel⟩
  · exact ⟨{5,6,7}, by decide +kernel⟩

theorem standard {Y A B C : Line} {x : Point}
    (y : Y.card = 9) (ya : A ⊆ Y) (yb : B ⊆ Y) (yc : C ⊆ Y)
    (a : A.card = 3) (b : B.card = 3) (c : C.card = 3)
    (xa : x ∈ A) (xb : x ∈ B) (ab : (A ∩ B).card ≤ 1)
    (ac : (A ∩ C).card ≤ 1) (orient : (B ∩ C).card ≤ (A ∩ C).card) :
    ∃ G ∈ types3, ∃ σ : Point ↪ Point, Y.map σ = firstNine ∧ σ x = 0 ∧
      send σ {A,B,C} = model G := by
  have sub : A ∩ B ∩ C ⊆ B ∩ C := fun _ h =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp h).2⟩
  obtain ⟨G,m,h1,h2,h3⟩ := fourTypes _ _ _ orient ac (card_le_card sub)
  have basics : ∀ G ∈ types3, G ⊆ firstNine ∧ G.card = 3 := by
    intro K k
    simp only [types3,mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl|rfl <;> decide +kernel
  have one : (A ∩ B).card = 1 := le_antisymm ab (card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)
  obtain ⟨σ,sy,sa,sb,sc⟩ := rename ya yb yc (show left3 ⊆ firstNine by decide +kernel)
    (show right3 ⊆ firstNine by decide +kernel) (basics _ m).1
    (y.trans (by decide +kernel)) (a.trans (by decide +kernel)) (b.trans (by decide +kernel))
    (c.trans (basics _ m).2.symm) (one.trans (by decide +kernel)) h1.symm h2.symm h3.symm
  refine ⟨G,m,σ,sy,?_,?_⟩
  · have j : σ x ∈ left3 ∩ right3 :=
      mem_inter.mpr ⟨sa ▸ mem_map_of_mem σ xa,sb ▸ mem_map_of_mem σ xb⟩
    rw [show left3 ∩ right3 = ({0} : Line) by decide +kernel] at j
    exact mem_singleton.mp j
  · simp only [send,image_insert,image_singleton,sa,sb,sc,model]
end Cells
end EFL13M33Three.QuadNine
