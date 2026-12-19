module
public import EFL13.M33Three.LeafTableJobCentre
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

theorem junction (h : Local G F) (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i)
    (ok : cells G (quint 1 1 1 2 2) star5)
    (n : ¬ G 0 4) (m : ¬ G 1 4) (p : G 0 1) (q : ¬ G 1 2) : Works G F pale := by
  have ne : F 0 ≠ F 1 := fun e => h.equal 0 1 4 (sz 0) e (by decide) (by decide) n m p
  have z := twinLeaf h (sz 1) (sz 2) (by decide) q
  obtain ⟨a,b,c,d,na,nb,nc,nd,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    hub (sz 0) (sz 1) (sz 3) (sz 4) ne
  obtain ⟨u,v,xu,yu,xv,yv,au,av,bu,cv,uv⟩ := spokes (sz 0) (sz 1) a b c
  obtain ⟨r,i⟩ := room (sz 1) b u
  obtain ⟨t,j⟩ := room (sz 1) c v
  let f : Fin 8 → C := fun x => if x = 0 then a else if x = 1 then b else if x = 2 then c
    else if x = 3 then d else if x = 4 then u else if x = 5 then v else if x = 6 then r else t
  refine realize (f:=f) sz ok ?_ ?_ (quotaStar f)
  · intro x
    rcases index5 x with rfl|rfl|rfl|rfl|rfl
    · exact row3 (f:=f) (x:=0) (y:=4) (z:=5) na xu xv au av uv
    · exact openRow (f:=f) (x:=1) (y:=4) (z:=6) nb yu bu i
    · rw [z]
      exact openRow (f:=f) (x:=2) (y:=5) (z:=7) nc yv cv j
    · change clean (F 3) f {0,1,2,3}
      exact add ha (by simp [f,ab,ac,ad]) (row3 hb hc hd bc bd cd)
    · exact single (f:=f) (i:=3) nd
  intro x hx
  change x ∈ ({6,7} : Finset (Fin 8)) at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact i.1
  · exact j.1

theorem overfull (h : Local G F) (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i)
    (x : ¬ G 0 4) (y : ¬ G 1 4) (z : ¬ G 2 4)
    (p : G 0 1) (q : G 0 2) (r : G 1 2) : False := by
  have tag (i : I5) (s : (F i).card = 1) (ne : i ≠ 4) (n : ¬ G i 4) :
      ∃ u ∈ F 4, F i = {u} := by
    obtain ⟨u,m,w⟩ := h.share _ _ ne n
    exact ⟨u,w,(eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simp [s])).symm⟩
  obtain ⟨a,ma,ea⟩ := tag 0 (sz 0) (by decide) x
  obtain ⟨b,mb,eb⟩ := tag 1 (sz 1) (by decide) y
  obtain ⟨c,mc,ec⟩ := tag 2 (sz 2) (by decide) z
  have ab : a ≠ b := by
    rintro rfl
    exact h.equal 0 1 4 (sz 0) (ea.trans eb.symm) (by decide) (by decide) x y p
  have ac : a ≠ c := by
    rintro rfl
    exact h.equal 0 2 4 (sz 0) (ea.trans ec.symm) (by decide) (by decide) x z q
  have bc : b ≠ c := by
    rintro rfl
    exact h.equal 1 2 4 (sz 1) (eb.trans ec.symm) (by decide) (by decide) y z r
  have le := card_le_card (show ({a,b,c} : Finset C) ⊆ F 4 by
    intro w m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption)
  rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩,sz] at le
  exact (by decide : ¬ 3 ≤ quint 1 1 1 2 2 4) le

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
