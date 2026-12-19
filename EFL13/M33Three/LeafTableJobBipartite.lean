module
public import EFL13.M33Three.LeafTableJobRows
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
variable {G : I5 → I5 → Prop} {F : I5 → Finset C}

theorem grid5 (h : Local G F) (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i)
    (ok : cells G (quint 1 1 1 2 2) rectangle5)
    (n : ¬ G 0 1) (m : ¬ G 0 2) : Works G F pale := by
  have y := twinLeaf h (sz 0) (sz 1) (by decide) n
  have z := twinLeaf h (sz 0) (sz 2) (by decide) m
  have cap : 3 ≤ ((F 0 ∪ F 3)ᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le (F 0) (F 3)
    have p : (F 0).card = 1 := sz 0
    have q : (F 3).card = 2 := sz 3
    omega
  obtain ⟨V,sub,three⟩ := exists_subset_card_eq cap
  have free (i) (mi : i ∈ V) : i ∉ F 0 ∧ i ∉ F 3 := by
    simpa only [mem_compl,mem_union,not_or] using sub mi
  obtain ⟨g,inj,out,diff⟩ := replaceThree V (F 0) (F 4) three (sz 0) (sz 4)
    (disjoint_left.mpr fun i mi => (free i mi).1)
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp three
  have ma : a ∈ V := by simp [e]
  have mb : b ∈ V := by simp [e]
  have mc : c ∈ V := by simp [e]
  obtain ⟨r,t,u,i,j,l,neq⟩ := slots (d:=g b) (e:=g c) (f:=g a) (sz 0) ab ac bc
  let f : Fin 9 → C := fun x => if x = 0 then a else if x = 1 then b else if x = 2 then c
    else if x = 3 then g b else if x = 4 then g c else if x = 5 then g a
    else if x = 6 then r else if x = 7 then t else u
  refine realize (f:=f) sz ok ?_ ?_ (quotaGrid (f:=f) neq)
  · intro x
    rcases index5 x with rfl|rfl|rfl|rfl|rfl
    · exact openRow (f:=f) (x:=0) (y:=3) (z:=6) (free a ma).1 (out b mb).1
        (diff _ mb _ ma ab.symm).symm i
    · rw [y]
      exact openRow (f:=f) (x:=1) (y:=4) (z:=7) (free b mb).1 (out c mc).1
        (diff _ mc _ mb bc.symm).symm j
    · rw [z]
      exact openRow (f:=f) (x:=2) (y:=5) (z:=8) (free c mc).1 (out a ma).1
        (diff _ ma _ mc ac).symm l
    · exact row3 (f:=f) (x:=0) (y:=1) (z:=2) (free a ma).2 (free b mb).2 (free c mc).2 ab ac bc
    · exact row3 (f:=f) (x:=3) (y:=4) (z:=5) (out b mb).2 (out c mc).2 (out a ma).2
        (fun h => bc (inj mb mc h)) (fun h => ab (inj ma mb h.symm)) (fun h => ac (inj ma mc h.symm))
  intro x hx
  change x ∈ ({6,7,8} : Finset (Fin 9)) at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact i.1
  · exact j.1
  · exact l.1

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
