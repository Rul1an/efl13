module
public import EFL13.M33Three.LeafTableOpposite
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem twins {G : I4 → I4 → Prop} {F : I4 → Finset C} (h : Local G F)
    (size : ∀ i, (F i).card = 1) {x y : I4} (ne : x ≠ y) (m : ¬ G x y) : F x = F y := by
  obtain ⟨i,u,v⟩ := h.share x y ne m
  obtain ⟨a,ha⟩ := card_eq_one.mp (size x)
  obtain ⟨b,hb⟩ := card_eq_one.mp (size y)
  rw [ha,mem_singleton] at u
  rw [hb,mem_singleton] at v
  rw [ha,hb,← u,← v]

theorem cycle {G : I4 → I4 → Prop} {F : I4 → Finset C}
    (h : Local G F) (size : ∀ i, (F i).card = 1)
    (p : G 0 2) (q : G 0 3) (r : G 1 2) (s : G 1 3)
    (order : G 0 1 → G 2 3) : Works G F pale := by
  let X := F 0 ∪ F 1
  let Y := F 2 ∪ F 3
  let S := X ∪ Y
  have bound (x y : I4) : (F x ∪ F y).card ≤ 2 := by
    have := card_union_le (F x) (F y)
    rw [size,size] at this
    exact this
  have base : S.card ≤ X.card + Y.card := card_union_le _ _
  have twoX : X.card ≤ 2 := bound _ _
  have twoY : Y.card ≤ 2 := bound _ _
  have lo : ∀ i, 1 ≤ (F i).card := fun i => (size i).ge
  by_cases m : G 0 1
  · have le : S.card ≤ 4 := by omega
    obtain ⟨b,c,hb,hc,bc⟩ := spare S S le le
    have four (U : Finset C) (k : U.card ≤ 2) : (insert b (insert c U)).card ≤ 4 := by
      have := card_insert_le b (insert c U)
      have := card_insert_le c U
      omega
    obtain ⟨a,f,au,fv,_⟩ := spare _ _ (four X twoX) (four Y twoY)
    simp only [mem_insert,not_or] at au fv
    exact opp h lo p q r s (fun g => (g m).elim) (fun g => (g (order m)).elim)
      (fun g => (g m).elim) au.2.2 fv.2.2 hb hc bc au.1 au.2.1 fv.1 fv.2.1
  have x1 : X.card = 1 := by unfold X; rw [twins h size (by decide) m,union_idempotent,size]
  have choose (a f : C) (ma : a ∈ pale) (mf : f ∈ pale) (au : a ∉ S) (fv : f ∉ S)
      (n : ¬ G 2 3 → a ≠ f) (small : (insert a (insert f S)).card ≤ 4) : Works G F pale := by
    obtain ⟨b,c,hb,hc,bc⟩ := spare _ _ small small
    simp only [mem_insert,not_or] at hb hc
    exact opp h lo p q r s (fun _ => ma) (fun _ => mf) (fun _ => n)
      (fun u => au (mem_union_left _ u)) (fun v => fv (mem_union_right _ v)) hb.2.2 hc.2.2 bc
      (Ne.symm hb.1) (Ne.symm hc.1) (Ne.symm hb.2.1) (Ne.symm hc.2.1)
  by_cases n : G 2 3
  · obtain ⟨a,ma,au⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < pale.card by rw [show pale.card = 4 by decide]; omega)
    apply choose a a ma ma au au (fun g => (g n).elim)
    rw [insert_idem]
    have := card_insert_le a S
    omega
  have y1 : Y.card = 1 := by unfold Y; rw [twins h size (by decide) n,union_idempotent,size]
  obtain ⟨a,ma,f,mf,af,au,fv⟩ := twoLight S (by omega)
  apply choose a f ma mf au fv (fun _ => af)
  have := card_insert_le a (insert f S)
  have := card_insert_le f S
  omega

end Table
end EFL13M33Three.Outside.Regular.Leaf
