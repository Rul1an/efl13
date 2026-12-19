module
public import EFL13.M33Three.LeafPentPlace
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

variable {o n : ℕ} {E : Edges}

theorem chainEdge {k : ℕ} (h : k < n) :
    (o+2*k,o+2*k+1) ∈ chain o n :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩

theorem Trail.runA (h : Trail O a b t u) (g : Board O a b)
    (len : t ≤ 2*n) (sub : ∀ e ∈ chain o n, e ∈ E)
    (end' : t % 2 = 0 → a (u t) = u t ∧ (o+t,o+t) ∈ E) :
    Runs t u a o E := by
  intro i m
  by_cases z : i = t ∧ t%2 = 0
  · rw [z.1]; exact ⟨t,le_rfl,(end' z.2).1,.inl (end' z.2).2⟩
  let k := i/2
  have l : 2*k+1 ≤ t := by unfold k; omega
  have e := h.aa k l
  have j := sub _ (chainEdge (k:=k) (by omega))
  rcases (show i = 2*k ∨ i = 2*k+1 by unfold k; omega) with v|v
  · rw [v]; exact ⟨2*k+1,l,e,.inl (by rw [← Nat.add_assoc]; exact j)⟩
  rw [v]
  exact ⟨2*k,by omega,(congrArg a e.symm).trans (g.aInv _),.inr (by rw [← Nat.add_assoc]; exact j)⟩

theorem Trail.runB (h : Trail O a b t u) (g : Board O a b)
    (len : t ≤ 2*n+1) (sub : ∀ e ∈ chain (o+1) n, e ∈ E)
    (start : ∃ j ≤ t, b (u 0) = u j ∧ edge E o (o+j))
    (end' : t % 2 = 1 → ∃ j ≤ t, b (u t) = u j ∧ edge E (o+t) (o+j)) :
    Runs t u b o E := by
  intro i m
  by_cases y : i = 0
  · subst i; exact start
  by_cases z : i = t ∧ t%2 = 1
  · rw [z.1]; exact end' z.2
  let k := (i-1)/2
  have l : 2*k+2 ≤ t := by unfold k; omega
  have e := h.bb k l
  have j := sub _ (chainEdge (k:=k) (by omega))
  rw [show o+1+2*k = o+(2*k+1) by omega,show o+(2*k+1)+1=o+(2*k+2) by omega] at j
  rcases (show i = 2*k+1 ∨ i = 2*k+2 by unfold k; omega) with v|v
  · rw [v]; exact ⟨2*k+2,l,e,.inl j⟩
  rw [v]
  exact ⟨2*k+1,by omega,(congrArg b e.symm).trans (g.bInv _),.inr j⟩

theorem chainJoin (o m n : ℕ) :
    chain o m ++ chain (o+2*m) n = chain o (m+n) := by
  unfold chain
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1 <;> omega

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
