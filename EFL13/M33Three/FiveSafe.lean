module
public import EFL13.M33Three.FiveShapeList

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW FiveRup

def count (k : Kind) := k.1.toNat + k.2.1.toNat + k.2.2.toNat

structure Rules (A B C : Line) (D : Point → Finset Nat) : Prop where
  cap : ∀ x, count (flags A B C x) + (D x).card ≤ 4
  three : ∀ x y z i, x ≠ y → x ≠ z → y ≠ z → i ∈ D x → i ∈ D y → i ∈ D z → False
  pair : ∀ x y i j, x ≠ y → i ≠ j → i ∈ D x → j ∈ D x → i ∈ D y → j ∈ D y → False
  common : ∀ x ∈ B ∩ C, ∀ y ∈ B ∩ C, x ≠ y → ∀ i, i ∈ D x → i ∈ D y → False

def pt (e : Equiv.Perm Point) (x : Nat) := e ⟨x%13,by omega⟩
def model (e : Equiv.Perm Point) (D : Point → Finset Nat) : Model :=
  fun j => decide (j%4 ∈ D (pt e (j/4)))

theorem lookup (e : Equiv.Perm Point) (D : Point → Finset Nat) (x i : Nat) (h : i < 4) :
    model e D (idx x i) = true ↔ i ∈ D (pt e x) := by
  unfold model idx
  rw [show (4*x+i)%4 = i by omega,show (4*x+i)/4 = x by omega,decide_eq_true_eq]

set_option maxHeartbeats 800000 in
theorem safe {A B C : Line} {D : Point → Finset Nat} {p : Shape} {e : Equiv.Perm Point}
    (g : good p) (move : ∀ x, flags A B C (e x) = code p x) (h : Rules A B C D) :
    Safe p (model e D) := by
  have lim : width p ≤ 10 := by unfold width;unfold good at g;omega
  have diff {x y : Nat} (l : x < y) (r : y < width p) : pt e x ≠ pt e y := by
    intro eq
    have q : x%13 = y%13 := congrArg Fin.val (e.injective eq)
    omega
  have lab {x : Nat} (hx : x < width p) :
      flags A B C (pt e x) = (short p x,mid p x,long p x) := by
    unfold pt
    rw [move,code]
    simp only [Nat.mod_eq_of_lt (show x < 13 by omega)]
    simp [hx]
  have bc {x : Nat} (l : x < p.n) (r : x < width p) : pt e x ∈ B ∩ C := by
    have he := lab r
    have m : x < 4 := lt_of_lt_of_le l g.1
    simp only [flags,Prod.mk.injEq,mid,long,decide_eq_true m,decide_eq_true (Or.inl l :
      x < p.n ∨ 4 ≤ x ∧ x < 8 - p.n),decide_eq_true_eq] at he
    exact mem_inter.mpr he.2
  intro b ok
  by_contra no
  have hit {x i : Nat} (hi : i < 4) (mem : idx x i ∈ b.bits) : i ∈ D (pt e x) := by
    refine (lookup e D x i hi).mp ?_
    cases eq : model e D (idx x i)
    · exact False.elim (no ⟨_,mem,eq⟩)
    rfl
  cases b with
  | point x is =>
    simp only [Ban.legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨hx,lt,nd⟩,bd⟩ := ok
    have sub : is.toFinset ⊆ D (pt e x) := by
      intro i hi
      have u := List.mem_toFinset.mp hi
      exact hit (bd i u) (List.mem_map.mpr ⟨i,u,rfl⟩)
    have bound := card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at bound
    have cap := h.cap (pt e x)
    rw [lab hx] at cap
    exact (not_lt.mpr ((Nat.add_le_add_left bound (num p x)).trans cap)) lt
  | three x y z i =>
    obtain ⟨a,b,c,d⟩ := of_decide_eq_true (show decide (x < y ∧ y < z ∧ z < width p ∧ i < 4) = true from ok)
    exact h.three _ _ _ i (diff a (lt_trans b c)) (diff (lt_trans a b) c) (diff b c)
      (hit d (by simp [Ban.bits])) (hit d (by simp [Ban.bits])) (hit d (by simp [Ban.bits]))
  | pair x y i j =>
    simp only [Ban.legal,decide_eq_true_eq] at ok
    obtain ⟨a,b,c,d⟩ := ok
    exact h.pair _ _ i j (diff a b) (ne_of_lt c)
      (hit (lt_trans c d) (by simp [Ban.bits])) (hit d (by simp [Ban.bits]))
      (hit (lt_trans c d) (by simp [Ban.bits])) (hit d (by simp [Ban.bits]))
  | common x y i =>
    simp only [Ban.legal,decide_eq_true_eq] at ok
    obtain ⟨a,b,c,d⟩ := ok
    exact h.common _ (bc (lt_trans a b) (lt_trans a c)) _ (bc b c) (diff a c) i
      (hit d (by simp [Ban.bits])) (hit d (by simp [Ban.bits]))
end EFL13M33Three.FiveBoard
