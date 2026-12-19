module
public import EFL13.M33Three.LeafPentClash
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

theorem extraOutside (m : U ∈ extra Q x y) (p : P) (j : p ∈ U) : p ∈ field x y :=
  inField.mpr ⟨fun e => (memExtra.mp m).2.1 (e ▸ j),fun e => (memExtra.mp m).2.2 (e ▸ j)⟩

theorem gap (lin : Linear Q) (h : Numbered (field x y) a b d M N)
    (m : z ∈ field x y) (az : a z = z) (bz : b z = z) (nb : (still (field x y) b).card = 3)
    (u : U ∈ extra Q x y) (v : V ∈ extra Q x y) (ne : U ≠ V) (zu : z ∈ U) (zv : z ∈ V) :
    ∃ p ∈ field x y, z ≠ p ∧ (∃ T ∈ extra Q x y, z ∈ T ∧ p ∈ T) ∧
      (ink d z p ∉ M ∨ ink d z p ∉ N) := by
  let D := U.erase z ∪ V.erase z
  have du := (mem_filter.mp (memExtra.mp u).1)
  have dv := (mem_filter.mp (memExtra.mp v).1)
  have dis := EFL13M33Three.punctured_disjoint lin z du.1 dv.1 zu zv ne
  have size : D.card = 4 := by
    unfold D
    rw [card_union_of_disjoint dis,card_erase_of_mem zu,card_erase_of_mem zv,du.2,dv.2]
  have fields (p) (i : p ∈ D) :
      p ∈ field x y ∧ z ≠ p ∧ (∃ T ∈ extra Q x y, z ∈ T ∧ p ∈ T) := by
    rcases mem_union.mp i with l|l
    · obtain ⟨n,k⟩ := mem_erase.mp l
      exact ⟨extraOutside u p k,n.symm,U,u,zu,k⟩
    obtain ⟨n,k⟩ := mem_erase.mp l
    exact ⟨extraOutside v p k,n.symm,V,v,zv,k⟩
  have fi : Set.InjOn d ↑D := fun p i q j => h.inj (fields p i).1 (fields q j).1
  have four : (D.image d).card = 4 := (card_image_of_injOn fi).trans size
  have miss : d z ∉ D.image d := by
    intro w
    obtain ⟨p,i,e⟩ := mem_image.mp w
    exact (fields p i).2.1 (h.inj m (fields p i).1 e.symm)
  have sm (i) (w : i ∈ D.image d) : i < 11 := by
    obtain ⟨p,j,rfl⟩ := mem_image.mp w
    exact h.small p (fields p j).1
  have ca := h.first.use z m
  have cb := h.secondRow.use z m
  rw [az] at ca
  rw [bz] at cb
  obtain ⟨i,j,hole⟩ := changeSpoke (z:=d z) (h.overlap z m az bz nb) ca cb four miss sm (h.small z m)
  obtain ⟨p,r,rfl⟩ := mem_image.mp j
  obtain ⟨w,n,k⟩ := fields p r
  exact ⟨p,w,n,k,hole⟩

structure ExtraPaint (S : Family) (f : Line → ℕ) : Prop where
  high : ∀ U ∈ S, f U = 11 ∨ f U = 12
  inj : Set.InjOn f ↑S

theorem extraPaint (S : Family) (n : S.card ≤ 2) : ∃ f, ExtraPaint S f := by
  by_cases two : S.card = 2
  · obtain ⟨U,V,ne,rfl⟩ := card_eq_two.mp two
    refine ⟨fun W => if W = U then 11 else 12,?_,?_⟩
    · intro W _; split <;> simp
    intro L m K j h
    change L ∈ ({U,V} : Family) at m
    change K ∈ ({U,V} : Family) at j
    simp only [mem_insert,mem_singleton] at m j
    dsimp only at h
    split_ifs at h <;> grind
  exact ⟨fun _ => 11,fun _ _ => .inl rfl,fun _ m _ j _ => card_le_one.mp (by omega : S.card ≤ 1) _ m _ j⟩

theorem spare (S : Family) (f : Line → ℕ) (z : P) :
    (∃ k : ℕ, (k = 11 ∨ k = 12) ∧ ∀ T ∈ S, f T = k → z ∉ T) ∨
    (∃ U ∈ S, ∃ V ∈ S, U ≠ V ∧ z ∈ U ∧ z ∈ V) := by
  by_cases m : ∀ T ∈ S, f T = 11 → z ∉ T
  · exact .inl ⟨11,.inl rfl,m⟩
  by_cases n : ∀ T ∈ S, f T = 12 → z ∉ T
  · exact .inl ⟨12,.inr rfl,n⟩
  push Not at m n
  obtain ⟨U,u,c,i⟩ := m
  obtain ⟨V,v,e,j⟩ := n
  exact .inr ⟨U,u,V,v,by rintro rfl; omega,i,j⟩

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
