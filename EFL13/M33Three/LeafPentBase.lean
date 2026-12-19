module
public import EFL13.M33Three.LeafPentPhysical
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

variable {c : ℕ}

def RowUse (O : Line) (x : P) (a : P → P) (d : P → ℕ) (U : Line) (c : ℕ) :=
  ∃ p ∈ O, U = {x,p,a p} ∧ c = ink d p (a p)

def Single (x : P) (a : P → P) (p : P) (U : Line) := U = {x,p} ∧ a p = p

structure Old (x y : P) (a b : P → P) (d : P → ℕ) (U : Line) (c : ℕ) : Prop where
  low : c < 11
  atX : x ∈ U → RowUse (field x y) x a d U c
  atY : y ∈ U → RowUse (field x y) y b d U c
  atP : ∀ p ∈ field x y, p ∈ U → ∃ q ∈ field x y, q ∈ U ∧ c = ink d p q ∧
    (p = q → Single x a p U ∨ Single y b p U)

theorem Old.flip (h : Old x y a b d U c) : Old y x b a d U c := by
  refine ⟨h.low,by rw [flipField]; exact h.atY,by rw [flipField]; exact h.atX,?_⟩
  rw [flipField y x]
  intro p m n
  obtain ⟨q,i,j,r,s⟩ := h.atP _ m n
  exact ⟨q,i,j,r,fun e => (s e).symm⟩

theorem inkLt (d : P → ℕ) (p q : P) : ink d p q < 11 := Nat.mod_lt _ (by decide)

theorem oldArm (ne : x ≠ y) (g : Star Q x (field x y) a) (m : p ∈ field x y) :
    Old x y a b d {x,p,a p} (ink d p (a p)) := by
  have ap := g.closed _ m
  refine ⟨inkLt _ _ _,fun _ => ⟨p,m,rfl,rfl⟩,?_,?_⟩
  · intro j
    simp [ne.symm,((inField.mp m).2).symm,((inField.mp ap).2).symm] at j
  intro z n h
  simp only [mem_insert,mem_singleton] at h
  rcases h.resolve_left (inField.mp n).1 with rfl|rfl
  · refine ⟨a z,ap,by simp,rfl,fun e => .inl ⟨?_,e.symm⟩⟩
    rw [← e,insert_eq_of_mem (mem_singleton_self _)]
  refine ⟨p,m,by simp,inkSymm _ _ _,fun e => .inl ⟨?_,?_⟩⟩
  · rw [e,insert_eq_of_mem (mem_singleton_self _)]
  rw [g.inv,e]

theorem oldPair (m : p ∈ field x y) (n : q ∈ field x y) (ne : p ≠ q) :
    Old x y a b d {p,q} (ink d p q) := by
  obtain ⟨px,py⟩ := inField.mp m
  obtain ⟨qx,qy⟩ := inField.mp n
  refine ⟨inkLt _ _ _,by simp [px.symm,qx.symm],by simp [py.symm,qy.symm],?_⟩
  intro z _ h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨q,n,by simp,rfl,fun e => (ne e).elim⟩
  exact ⟨p,m,by simp,inkSymm _ _ _,fun e => (ne e.symm).elim⟩

theorem base (lin : Linear Q) (ne : x ≠ y) (ga : Star Q x (field x y) a)
    (gb : Star Q y (field x y) b) (d : P → ℕ) (m : U ∈ Q) (lo : 2 ≤ U.card)
    (hi : U.card ≤ 3) (free : Free Q x y) (out : U ∉ extra Q x y) (notxy : U ≠ {x,y}) :
    ∃ c, Old x y a b d U c := by
  have both : ¬ (x ∈ U ∧ y ∈ U) := by
    rintro ⟨i,j⟩
    by_cases h : U.card = 3
    · exact free _ (mem_filter.mpr ⟨m,h⟩) i j
    exact notxy (eq_of_subset_of_card_le (show ({x,y} : Line) ⊆ U from
      insert_subset i (singleton_subset_iff.mpr j)) (by rw [card_pair ne]; omega)).symm
  have find (z : P) (i : z ∈ U) : ∃ p ∈ U, p ≠ z := by
    obtain ⟨p,j⟩ := card_pos.mp (show 0 < (U.erase z).card by rw [card_erase_of_mem i]; omega)
    exact ⟨p,mem_of_mem_erase j,(mem_erase.mp j).1⟩
  by_cases i : x ∈ U
  · obtain ⟨p,j,h⟩ := find _ i
    have r := (inField (x:=x) (y:=y) (p:=p)).mpr ⟨h,fun e => both ⟨i,e ▸ j⟩⟩
    rw [Star.actual lin ga r m lo hi i j]
    exact ⟨_,oldArm ne ga r⟩
  by_cases j : y ∈ U
  · obtain ⟨p,k,h⟩ := find _ j
    rw [flipField] at gb
    have r := (inField (x:=y) (y:=x) (p:=p)).mpr ⟨h,fun e => i (e ▸ k)⟩
    rw [Star.actual lin gb r m lo hi j k]
    exact ⟨_,(oldArm ne.symm gb r).flip⟩
  have non : U.card ≠ 3 := fun e => out (memExtra.mpr ⟨mem_filter.mpr ⟨m,e⟩,i,j⟩)
  obtain ⟨p,q,diff,rfl⟩ := card_eq_two.mp (show U.card = 2 by omega)
  simp only [mem_insert,mem_singleton,not_or] at i j
  exact ⟨_,oldPair (inField.mpr ⟨Ne.symm i.1,Ne.symm j.1⟩) (inField.mpr ⟨Ne.symm i.2,Ne.symm j.2⟩) diff⟩

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
