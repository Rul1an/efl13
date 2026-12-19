module
public import EFL13.M33Three.ReciprocalPairSignal
public import EFL13.M33Three.ReciprocalTwoBatchSlimSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)

/-- Nine blocks of D.w bits, one block per shade, for a point outside the row. -/
def options (D : Stripe3.Board) (roots r : Rep) (x : ℕ) : ℕ :=
  if r.any (fun m => m.testBit x) then 0 else
    let all := (1 <<< (D.w*9)) - 1
    let used := Stripe3.pack D r ||| Stripe3.pack D ((edges roots).filter (fun m => m.testBit x))
    all ^^^ (all &&& used)

theorem optionsOK {T C : Family} {D : Stripe3.Board} {roots r : Rep}
    {g : Line → Shade} {k : ℕ}
    (ls : Stripe3.Listed T roots) (cs : C.image mask = r.toFinset)
    (sc : C ⊆ net firstTen T)
    (valid : ∀ L ∈ net firstTen T, Stripe3.lit D k L (g L))
    (live : (Stripe3.full D).testBit k = true) (x : Fin 10) (i t : Shade) (ne : i ≠ t)
    (bit : (options D roots r x.val).testBit (D.w*i.val+k) = true) :
    SlimAt firstTen T C g t (tenEmb x) i := by
  have inside (M : Line) (m : M ∈ C) : mask M ∈ r := by
    rw [← List.mem_toFinset,← cs]
    exact mem_image_of_mem _ m
  have hk : k < D.w := by
    rwa [Stripe3.full,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at live
  have lt : D.w*i.val+k < D.w*9 := by
    have le := Nat.mul_le_mul_left D.w (show i.val+1 ≤ 9 from i.isLt)
    rw [Nat.mul_add,Nat.mul_one] at le
    omega
  unfold options at bit
  split at bit
  · simp at bit
  next outside =>
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.true_and] at bit
    refine ⟨mem_map.mpr ⟨x,mem_univ _,rfl⟩,?_,ne,?_,?_⟩
    · intro M m xm
      exact outside (List.any_eq_true.mpr ⟨mask M,inside M m,(bit_mask _ (tenEmb x)).mpr xm⟩)
    · intro h
      obtain ⟨M,m,e⟩ := mem_image.mp h
      have lit := valid M (sc m)
      rw [e] at lit
      have hit : (Stripe3.pack D r).testBit (D.w*i.val+k) = true :=
        Stripe3.packed (inside M m) lit
      simp [hit] at bit
    · intro M m xm e
      have lit := valid M m
      rw [e] at lit
      have edge : mask M ∈ (edges roots).filter (fun n => n.testBit x.val) :=
        List.mem_filter.mpr ⟨listed_edges ls m,(bit_mask _ (tenEmb x)).mpr xm⟩
      have hit : (Stripe3.pack D ((edges roots).filter (fun n => n.testBit x.val))).testBit
          (D.w*i.val+k) = true := Stripe3.packed edge lit
      simp [hit] at bit

end EFL13M33Three.QuadNine.Walk10.Few
