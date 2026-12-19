module
public import EFL13.M33Three.LeafReservePick
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Reserve
variable {x y p : P} {W : P → Finset C}

theorem less (xl : x ∈ L) (m : i ∈ W x) (j : C) :
    (load (insert {x,y} H) L (give c x y i) (take W x i) j).card ≤ (load H L c W j).card := by
  let B := load H L c W j
  let A := load (insert {x,y} H) L (give c x y i) (take W x i) j
  have inside (p) (pl : p ∈ L) (a : p ∈ A) : p ∈ B ∧ (p = x → j ≠ i) := by
    have mem : j ∈ take W x i p := by simpa [A,load,pl] using a
    simp only [B,load,mem_filter,mem_univ,pl,ite_true,true_and]
    by_cases eq : p = x
    · simp [take,eq] at mem
      exact ⟨eq.symm ▸ mem.2,fun _ => mem.1⟩
    · exact ⟨by simpa [take,eq] using mem,fun e => (eq e).elim⟩
  have outside (p) (pl : p ∉ L) (a : p ∈ A) : (p = y ∧ i = j) ∨ p ∈ B := by
    have mem : j ∈ used (insert {x,y} H) (give c x y i) p := by simpa [A,load,pl] using a
    rcases old mem with ⟨e,g⟩|u
    · exact .inl ⟨e.resolve_left (fun eq => pl (eq.symm ▸ xl)),g⟩
    · exact .inr (by simp [B,load,pl,u])
  by_cases eq : i = j
  · subst j
    have sub : A ⊆ insert y (B.erase x) := by
      intro p a
      by_cases pl : p ∈ L
      · obtain ⟨u,v⟩ := inside p pl a
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => v e rfl,u⟩)
      rcases outside p pl a with ⟨e,_⟩|u
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => pl (e.symm ▸ xl),u⟩)
    have xb : x ∈ B := by simp [B,load,xl,m]
    have le := (card_le_card sub).trans (card_insert_le _ _)
    change A.card ≤ B.card
    rw [card_erase_of_mem xb] at le
    have := card_pos.mpr ⟨x,xb⟩
    omega
  · apply card_le_card
    intro p a
    by_cases pl : p ∈ L
    · exact (inside p pl a).1
    exact (outside p pl a).resolve_left (fun h => eq h.2)

theorem paint (ok : Valid H c) (fresh : ({x,y} : Line) ∉ H)
    (u : i ∉ used H c x) (v : i ∉ used H c y) :
    Valid (insert {x,y} H) (give c x y i) := by
  have keep (T) (ht : T ∈ H) : give c x y i T = c T :=
    ite_eq_right (fun e : T = ({x,y} : Line) => fresh (e ▸ ht))
  have miss (p : P) (pl : p ∈ ({x,y} : Line)) (T) (ht : T ∈ H) (pt : p ∈ T) :
      give c x y i {x,y} ≠ give c x y i T := by
    rw [keep _ ht,show give c x y i {x,y} = i from ite_eq_left rfl]
    intro e
    have mem : i ∈ used H c p := mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,pt⟩,e.symm⟩
    simp only [mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl
    · exact u mem
    · exact v mem
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_insert.mp mt with rfl|a <;> rcases mem_insert.mp mu with rfl|j
  · rfl
  · exact (miss p pt U j pu eq).elim
  · exact (miss p pu T a pt eq.symm).elim
  rw [keep T a,keep U j] at eq
  exact ok p (mem_filter.mpr ⟨a,pt⟩) (mem_filter.mpr ⟨j,pu⟩) eq

end Reserve
end EFL13M33Three.Outside.Regular.Leaf
